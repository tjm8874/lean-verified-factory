#!/usr/bin/env python3
"""Two fixed offline probes. Record observations before opening the historical references."""

import argparse
import sqlite3
import sys
from contextlib import closing
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "scripts"))
from replay_requirements import run
from requirement_data import digest, encoded, require, write_new

INITIAL = "d38995531d30b0b19618bbc16da6fc3c5e962b6e48d127aee39bd1a46c990d1f"
CORRECTED = "03664d12b707da5669f649c314574182c248dadd1a4d2557d5ed766b0ebf09f7"


def pagination():
    with closing(sqlite3.connect(":memory:")) as db:
        db.execute(
            "CREATE TABLE sessions (stamp INTEGER NOT NULL, id TEXT PRIMARY KEY)"
        )
        db.executemany("INSERT INTO sessions VALUES (?,?)", [(100, "s1"), (100, "s2")])
        order = " ORDER BY stamp DESC, id ASC"
        full = db.execute("SELECT stamp,id FROM sessions" + order).fetchall()
        stamp, first = db.execute(
            "SELECT stamp,id FROM sessions" + order + " LIMIT 1"
        ).fetchone()
        time = db.execute(
            "SELECT id FROM sessions WHERE stamp < ?" + order + " LIMIT 1", (stamp,)
        )
        keys = db.execute(
            "SELECT id FROM sessions WHERE stamp < ? OR (stamp = ? AND id > ?)"
            + order
            + " LIMIT 1",
            (stamp, stamp, first),
        )
        return {
            "fixed_rows": full,
            "limit": 1,
            "time_only": [first] + [row[0] for row in time],
            "time_and_id": [first] + [row[0] for row in keys],
        }


# Synthetic vocabulary, two non-overlapping merges. No normalization or hidden start tokens.
MERGES = {b"ab": 256, "é".encode(): 257}


def one_shot(data):
    result = []
    pos = 0
    while pos < len(data):
        token = MERGES.get(data[pos : pos + 2])
        result.append(data[pos] if token is None else token)
        pos += 1 if token is None else 2
    return result


def streamed(chunks):
    output = []
    pending = b""
    for chunk in chunks:
        for byte in chunk:
            pair = pending + bytes([byte])
            if pair in MERGES:
                output.append(MERGES[pair])
                pending = b""
            else:
                output.extend(pending)
                pending = bytes([byte])
    output.extend(pending)  # Finalize once.
    return output


def boundaries():
    cases = []
    for text in ("", "a", "ab", "é", "aab", "abéab"):
        data = text.encode()
        expect = one_shot(data)
        for k in range(len(data) + 1):
            chunks = (data[:k], b"", data[k:])
            cases.append(
                {
                    "input_hex": data.hex(),
                    "split": k,
                    "one_shot": expect,
                    "streamed": streamed(chunks),
                    "reset_per_chunk": [i for chunk in chunks for i in one_shot(chunk)],
                }
            )
    return cases


def verify_history(path, pin, names):
    if path is None:
        return "not supplied"
    raw = path.read_bytes()
    require(digest(raw) == pin, "historical file digest mismatch")
    for name in names:
        require(
            ("\ntheorem " + name + " ").encode() in raw,
            "historical declaration missing",
        )
    return "file and declaration names matched"


def reproduce(out, rein=None, sonic=None):
    out.mkdir(mode=0o700)
    pages, cases = pagination(), boundaries()
    observations = encoded({"pages": pages, "chunks": cases})
    write_new(out / "observations.json", observations)
    # Open the fixed records and compare with the historical claims only after observation.
    require(
        pages["time_only"] == ["s1"] and pages["time_and_id"] == ["s1", "s2"],
        "cursor replay failed",
    )
    require(
        all(c["streamed"] == c["one_shot"] for c in cases), "split changed token IDs"
    )
    counterexamples = [c for c in cases if c["reset_per_chunk"] != c["one_shot"]]
    require(
        {("6162", 1), ("c3a9", 1)}
        <= {(c["input_hex"], c["split"]) for c in counterexamples},
        "negative controls failed",
    )
    reference = {
        "LeanRein": verify_history(
            rein,
            "0004742ec2a4563a0678ced1b575409c2b3b52ddaa047ad71b0335b83a782419",
            (
                "keyset_pagination_complete_and_unique",
                "keyset_missing_id_tiebreak_drops_rows",
            ),
        ),
        "LeanSonic": verify_history(
            sonic,
            "91fcac7fb6233badf3234739ddc9226fd9654210c4fc949981ec94578c054ca9",
            ("stream_chunks_obs_equiv_oneshot", "stream_splitAt_obs_equiv"),
        ),
    }
    state = out / "history.sqlite"
    run(HERE, state, out / "first", expected=INITIAL)
    second = run(HERE, state, out / "repeat", expected=INITIAL)
    corrected = run(
        HERE,
        state,
        out / "corrected",
        corrections=HERE / "corrections.jsonl",
        expected=CORRECTED,
    )
    late = run(HERE, state, out / "late", expected=INITIAL)
    require(sum(second["counts"]["added"].values()) == 0, "duplicate ingestion")
    require(corrected["newly_affected"] == ["demo-pages"], "wrong review target")
    require(
        late["reconsider"] == ["demo-pages"] and not late["newly_affected"],
        "stale delivery",
    )
    result = {
        "reference_checks": reference,
        "observations_sha256": digest(observations),
        "split_cases": len(cases),
        "reset_mismatches": len(counterexamples),
        "duplicate_proposals_created": second["counts"]["added"]["proposals"],
        "newly_affected": corrected["counts"]["newly_affected_decisions"],
        "applied": corrected["counts"]["applied"],
    }
    write_new(out / "result.json", encoded(result))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument(
        "--rein", type=Path, help="optional pinned RelationalSqlSpec.lean"
    )
    parser.add_argument(
        "--sonic", type=Path, help="optional pinned StreamingLexerEquiv.lean"
    )
    args = parser.parse_args()
    try:
        print(encoded(reproduce(args.out, args.rein, args.sonic)).decode(), end="")
    except (OSError, ValueError, TypeError, KeyError, sqlite3.Error):
        sys.exit(
            "Offline replay failed. Check version pins and use a new output directory."
        )
