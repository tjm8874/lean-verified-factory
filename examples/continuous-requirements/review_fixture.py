"""Read-only simulation. Never issue an approval or update a project."""
import json
from pathlib import Path
import sqlite3
from contextlib import closing
import subprocess
import tempfile

from reproduce import HERE, INITIAL, reproduce
from requirement_data import digest, encoded, require, write_new
from requirement_ledger import signer


def verified(packet, proofs, roster):
    keys = set()
    for role in ("draft", "review"):
        identity = "demo-" + role
        keys.add(signer(encoded(packet), proofs[role], roster[role], identity, role))
    require(len(keys) == 2, "reviewer must be independent")
    require(packet["simulation"] is True and packet["basis"] == INITIAL, "wrong scope")


def simulate(packet):
    # Ephemeral fixture identities. Neither key has deployment or approval authority.
    with tempfile.TemporaryDirectory() as tmp:
        proofs, roster = {}, {}
        for role in ("draft", "review"):
            key = Path(tmp) / role
            subprocess.run(["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", key],
                           check=True, timeout=15)
            roster[role] = key.with_suffix(".allowed")
            roster[role].write_text("demo-" + role + " " + key.with_suffix(".pub").read_text())
            proofs[role] = subprocess.run(
                ["ssh-keygen", "-Y", "sign", "-n", "factory." + role, "-f", key],
                input=encoded(packet), capture_output=True, check=True, timeout=15).stdout
        verified(packet, proofs, roster)
        try:
            verified(dict(packet, rule="changed"), proofs, roster)
        except ValueError:
            return
        raise ValueError("modified rule accepted")


def review(out):
    result = reproduce(out)
    facts = json.loads((out / "observations.json").read_text())
    require(digest((out / "observations.json").read_bytes()) == result["observations_sha256"],
            "observation drift")
    src = HERE / "Cursor.lean"
    packet = dict(simulation=True, basis=INITIAL, observations=result["observations_sha256"],
                  rule=digest(src.read_bytes()), effective="initial fixed rows only",
                  existing_data="unchanged", author="demo-draft", reviewer="demo-review",
                  decisions=[
                      ["time-only", "rejected", facts["pages"]["time_only"]],
                      ["fixed-cursor", "accepted", facts["pages"]["time_and_id"]],
                      ["production-tokenizer", "held", "missing product equivalence"],
                      ["per-chunk-reset", "rejected", result["reset_mismatches"]],
                      ["concurrent-update", "held", "no snapshot semantics"],
                  ])
    simulate(packet)
    # Only the initial, bounded simulation can produce an artifact. A later
    # correction is retained alongside it and prevents promotion.
    table = subprocess.check_output(["lean", "--run", src], timeout=90)
    require(digest(src.read_bytes()) == packet["rule"], "rule drift")
    values = [(int(a), int(b), {"true": 1, "false": 0}[c])
              for a, b, c in (x.split() for x in table.decode().splitlines())]
    require(len(values) == 9, "incomplete table")
    with closing(sqlite3.connect(":memory:")) as db:
        db.execute("CREATE TABLE rule(t,id,keep,PRIMARY KEY(t,id))")
        db.executemany("INSERT INTO rule VALUES (?,?,?)", values)
        for stamp in (99, 100, 101):
            for ident in range(3):
                observed = db.execute("SELECT keep FROM rule WHERE t=? AND id=?", (stamp, ident)).fetchone()
                require(observed == ((-stamp, ident) > (-100, 1),), "order mismatch")
    corrected = json.loads((out / "corrected/report.json").read_text())
    require(corrected["reconsider"] == ["demo-pages"], "missing review")
    packet["current"] = "reconsider"
    packet["human_approvals"] = 0
    packet["applied"] = result["applied"]
    write_new(out / "fixture.json", encoded(packet))
    write_new(out / "fixture.tsv", table.replace(b" ", b"\t"))
    write_new(out / "fixture.md", (
        "# Simulation only · " + packet["rule"] + "\n\n"
        "```mermaid\nflowchart TD\n  A[Fixed rows] --> B[Cursor table]\n"
        "  B --> C[9 checks]\n  C --> D[Correction requires reconsideration]\n```\n"
    ).encode())


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path)
    review(parser.parse_args().out)
