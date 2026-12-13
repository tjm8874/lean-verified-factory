"""Exercise both sides with the fictional retry example and throwaway keys."""

import json
import subprocess
import sys
import tempfile
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TRACE = ROOT / "scripts/check_requirement_trace.py"
EXPORT = ROOT / "scripts/export_requirement_inventory.py"
REVISION = "8a58d71d03a0bac544421ae40247adb5d42e6297"


def run(*args):
    return subprocess.run(
        args, cwd=ROOT, capture_output=True, check=True, timeout=120
    ).stdout


def main():
    with tempfile.TemporaryDirectory() as temp:
        d = Path(temp)
        inv = d / "inventory.json"
        digest = run(
            sys.executable,
            EXPORT,
            "--repo",
            ROOT,
            "--commit",
            REVISION,
            "--scope",
            HERE / "scope.json",
            "--out",
            inv,
        )
        if digest.decode().strip() != sha256(inv.read_bytes()).hexdigest():
            raise ValueError("inventory mismatch")
        for principal in ("demo", "ledger"):
            key = d / principal
            run("ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", key)
            key.with_suffix(".allowed").write_text(
                principal + " " + key.with_suffix(".pub").read_text()
            )
        inputs = [
            "--plan",
            ROOT / "skills/grill-human/assets/retry.json",
            "--units",
            HERE / "units.json",
            "--inventory",
            inv,
            "--inventory-sha256",
            digest.decode().strip(),
            "--commit",
            REVISION,
        ]
        doc = d / "approval"
        run(
            sys.executable,
            TRACE,
            "prepare",
            *inputs,
            "--approver",
            "demo",
            "--previous",
            "initial",
            "--out",
            doc,
        )
        run("ssh-keygen", "-Y", "sign", "-f", d / "demo", "-n", "factory.approval", doc)
        auth = [
            "--approval",
            doc,
            "--signature",
            d / "approval.sig",
            "--approvers",
            d / "demo.allowed",
            "--db",
            d / "events.db",
        ]
        head = d / "head"
        head.write_bytes(run(sys.executable, TRACE, "append", "--initial", *auth))
        run(
            "ssh-keygen",
            "-Y",
            "sign",
            "-f",
            d / "ledger",
            "-n",
            "factory.checkpoint",
            head,
        )
        receipt = run(
            sys.executable,
            TRACE,
            "check",
            *inputs,
            *auth,
            "--checkpoint-signature",
            d / "head.sig",
            "--checkpoint-sha256",
            sha256(head.read_bytes()).hexdigest(),
            "--auditors",
            d / "ledger.allowed",
        )
        print(
            json.dumps(
                {
                    "fixture": True,
                    "human_approval": False,
                    "trace": json.loads(receipt),
                },
                indent=2,
            )
        )


if __name__ == "__main__":
    main()
