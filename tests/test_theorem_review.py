"""Compiler-facing regressions for the optional semantic review."""

import hashlib
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / "scripts" / "check_theorem_locks.py"
EXAMPLE = ROOT / "examples" / "theorem-review"


class Review(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        root = Path(work.name)
        self.project = root / "spec"
        shutil.copytree(EXAMPLE, self.project, ignore=shutil.ignore_patterns(".lake"))
        self.src = self.project / "Spec.lean"
        self.original = self.src.read_text()
        self.locks = root / "locks.json"

    def cli(self, *flags, code=0):
        cmd = [
            sys.executable,
            str(CLI),
            str(self.project),
            "--review",
            "--json",
            "--locks",
            str(self.locks),
            *flags,
        ]
        if "--generate" not in flags:
            cmd.extend(["--review-sha256", self.pin])
        proc = subprocess.run(
            cmd, check=False, capture_output=True, text=True, timeout=180
        )
        self.assertEqual(proc.returncode, code, proc.stdout + proc.stderr)
        return json.loads(proc.stdout)

    def test_compiled_review_and_verified_reduction(self):
        self.pin = self.cli("--generate")["sha256"]
        self.assertEqual(self.pin, hashlib.sha256(self.locks.read_bytes()).hexdigest())
        baseline = json.loads(self.locks.read_bytes())
        self.assertEqual(self.cli()["observed"], baseline)
        rows = baseline["locks"]
        self.assertEqual(
            rows["allowed"]["questions"]["premise_at_nat_0_to_4"],
            [[True, True, False, False, False]],
        )
        self.assertTrue(rows["same"]["questions"]["conclusion_defeq"])
        self.assertIn("Ledger.literal", rows["allowed"]["spec"]["nodes"])
        self.src.write_text(
            self.original.replace(
                "theorem same : quota = ceiling",
                'local notation "capVal" => quota\n\n theorem same :  capVal /- spec -/ = ceiling',
            )
        )
        self.assertEqual(self.cli()["stale"], [])
        for changed in [
            self.original.replace("⟨1⟩", "⟨2⟩"),
            self.original.replace("(1 : Ticket).value", "(1 : Ticket).value + 0"),
        ]:
            self.src.write_text(changed)
            result = self.cli(code=1)
            self.assertEqual(result["stale"], ["allowed", "same"])
        inflated = self.original.replace(
            "quota = ceiling := by rfl",
            "quota = ceiling := by\n  have h : quota = ceiling := by rfl\n  exact h",
        )
        self.src.write_text(inflated)
        case = self.cli("--compress", "same", code=1)
        self.assertFalse(case["stale"])
        self.assertEqual(
            set(case["exceeded_limits"]["same"]), {"proof_tokens", "elab_heartbeats"}
        )
        self.assertEqual(case["proposal"]["verified"], rows["same"])
        self.assertEqual(self.src.read_text(), inflated)
        self.src.write_text(self.original + "\n#check MissingSymbol\n")
        self.assertEqual(self.cli(code=1)["status"], "FAIL")
        self.locks.write_bytes(self.locks.read_bytes() + b" ")
        self.assertEqual(self.cli(code=1)["status"], "FAIL")


if __name__ == "__main__":
    unittest.main()
