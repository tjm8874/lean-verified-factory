"""Service-side append and read-only audit for approved requirement records.

Keep the SQLite file private to the service. The client has no SQL interface.
The independently published, signed checkpoint is authoritative, including its age.
"""

import os
import re
import sqlite3
import subprocess
import tempfile
from contextlib import closing
from datetime import UTC, datetime
from pathlib import Path

from requirement_data import decode, digest, encoded, exact, require

ZERO = "0" * 64
SCHEMA = """
CREATE TABLE events(
 seq INTEGER PRIMARY KEY CHECK (seq>0),
 previous TEXT NOT NULL CHECK(length(previous)=64),
 event BLOB NOT NULL,
 hash TEXT NOT NULL CHECK(length(hash)=64)
) STRICT;
CREATE TRIGGER ordered BEFORE INSERT ON events
WHEN NEW.seq != COALESCE((SELECT MAX(seq) FROM events),0)+1
 OR NEW.previous != COALESCE((SELECT hash FROM events ORDER BY seq DESC LIMIT 1),printf('%064d',0))
BEGIN SELECT RAISE(ABORT,'not the next event'); END;
CREATE TRIGGER no_edit BEFORE UPDATE ON events
BEGIN SELECT RAISE(ABORT,'append only'); END;
CREATE TRIGGER no_delete BEFORE DELETE ON events
BEGIN SELECT RAISE(ABORT,'append only'); END;
"""


def signer(data, signature, allowed, identity, role):
    """Use distinct OpenSSH namespaces and trusted allowed_signers files."""
    require(
        re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9@._+-]{0,127}", identity), "invalid signer"
    )
    with tempfile.TemporaryDirectory() as tmp:
        sig = Path(tmp) / "signature"
        sig.write_bytes(signature)
        p = subprocess.run(
            [
                "ssh-keygen",
                "-Y",
                "verify",
                "-f",
                str(allowed.resolve()),
                "-I",
                identity,
                "-n",
                "factory." + role,
                "-s",
                str(sig),
            ],
            input=data,
            capture_output=True,
            check=False,
            timeout=30,
            env={"PATH": os.environ["PATH"], "LC_ALL": "C"},
        )
        fingerprint = re.search(rb" key (SHA256:[A-Za-z0-9+/]+)\s*$", p.stdout)
        require(p.returncode == 0 and fingerprint, "untrusted signature")
        return fingerprint.group(1)


def event_hash(seq, previous, event):
    return digest(
        b"factory.events.v1\0"
        + seq.to_bytes(8, "big")
        + bytes.fromhex(previous)
        + len(event).to_bytes(8, "big")
        + event
    )


def head(db):
    last = None
    previous = ZERO
    count = 0
    for seq, prev, payload, value in db.execute(
        "SELECT seq, previous, event, hash FROM events ORDER BY seq"
    ):
        require(
            seq == count + 1
            and prev == previous
            and value == event_hash(seq, prev, payload),
            "invalid ledger chain",
        )
        last = decode(payload)
        count, previous = seq, value
    if not count:
        return None, None
    return {
        "schema": "factory.head.v1",
        "repository": last["repository"],
        "count": count,
        "head": previous,
    }, last


def verify_head(snapshot, expected, proof, auditors, approver_key):
    require(
        snapshot is not None and digest(encoded(snapshot)) == expected,
        "stale or missing checkpoint",
    )
    key = signer(
        encoded(snapshot), proof.read_bytes(), auditors, "ledger", "checkpoint"
    )
    require(key != approver_key, "checkpoint and approval require separate keys")


def event_for(approval, signature):
    exact(approval, "schema previous approver prepared_at evidence")
    require(approval["schema"] == "factory.approval.v1", "unsupported approval")
    require(
        re.fullmatch(
            r"[\w.-]+/[\w.-]+", approval["evidence"]["inventory"]["repository"]
        ),
        "invalid repository",
    )
    return {
        "repository": approval["evidence"]["inventory"]["repository"],
        "approval_sha256": digest(encoded(approval)),
        "signature_sha256": digest(signature),
    }


def connect(path, mode):
    db = sqlite3.connect(
        path.resolve().as_uri() + "?mode=" + mode, uri=True, timeout=10
    )
    db.execute("PRAGMA trusted_schema=OFF")
    db.execute("PRAGMA recursive_triggers=ON")
    return db


def append(path, approval, signature, approvers, *, initial=False, previous=None):
    """Append one signed approval. Revisions require the independently trusted prior head."""
    event = event_for(approval, signature)
    key = signer(
        encoded(approval), signature, approvers, approval["approver"], "approval"
    )
    if initial:
        require(
            previous is None and approval["previous"] == "initial", "unexpected genesis"
        )
        os.close(os.open(path, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600))
    else:
        require(
            previous is not None and approval["previous"] == previous[0],
            "wrong predecessor",
        )
    with closing(connect(path, "rw")) as db, db:
        if initial:
            db.executescript(SCHEMA)
        db.execute("BEGIN IMMEDIATE")
        snapshot, _ = head(db)
        if initial:
            require(snapshot is None, "ledger already initialized")
        else:
            verify_head(snapshot, *previous, key)
            require(
                snapshot["repository"] == event["repository"], "different repository"
            )
        count = 1 if initial else snapshot["count"] + 1
        prev = ZERO if initial else snapshot["head"]
        payload = encoded({**event, "recorded_at": datetime.now(UTC).isoformat()})
        value = event_hash(count, prev, payload)
        db.execute("INSERT INTO events VALUES (?,?,?,?)", (count, prev, payload, value))
        expected = {
            "schema": "factory.head.v1",
            "repository": event["repository"],
            "count": count,
            "head": value,
        }
        require(head(db)[0] == expected, "append failed")
        return expected


def verify(path, approval, signature, approvers, checkpoint):
    expected = event_for(approval, signature)
    key = signer(
        encoded(approval), signature, approvers, approval["approver"], "approval"
    )
    with closing(connect(path, "ro")) as db:
        snapshot, event = head(db)
    verify_head(snapshot, *checkpoint, key)
    require(all(event[k] == v for k, v in expected.items()), "approval is not current")
    return snapshot
