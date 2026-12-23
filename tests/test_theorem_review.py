"""Compiler-facing regressions for the optional semantic review."""

import hashlib
import itertools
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

    def test_three_column_coverage(self):
        code = (ROOT / "scripts/review_questions.lean").read_text()
        helper = code[code.index("private def jointValues"):code.index("private def jointProbe")]
        proc = subprocess.run(["lean", "--stdin"], input="import Lean\n" + helper +
            "#eval IO.println (Lean.toJson ([false,true].map fun flag => "
            "(List.range 125).map fun i => jointValues 6 5 i flag)).compress\n",
            text=True, capture_output=True, timeout=60)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        for rows, expected in zip(json.loads(proc.stdout), [(396, 0, 25), (2500, 10, 0)], strict=True):
            coverage = sum(len({(r[i], r[j], r[k]) for r in rows})
                           for i, j, k in itertools.combinations(range(6), 3))
            increasing = sum(r[0] < r[1] < r[2] for r in rows)
            four = sum(r[:3] == [0, 0, 0] and r[5] == 1 for r in rows)
            self.assertEqual((coverage, increasing, four), expected)

    def test_independent_nat_witnesses(self):
        self.src.write_text(self.original + """
theorem six (a b c d e f : Nat) (h : a < b) (k : b < c) : a < c := by omega
theorem fourWay (a b c d e f : Nat) (h : a+b+c = 0) (k : f = 1) : a = 0 := by omega
theorem chain (x y z : Nat) (h : x < y) (k : y < z) : x < z := by omega
theorem cycle (x y z : Nat) (h : x < y) (k : y < x) : x < z := by omega
theorem gap (x y z : Nat) (h : x < y) (k : y + 5 ≤ z) : x < z := by omega
theorem impossible (x y : Nat) (h : x < y) (k : y < x) : False := by omega
theorem unknownCase (x : Nat) (h : ∀ n : Nat, n < x) : x = x := by rfl
""")
        self.pin = self.cli("--generate")["sha256"]

        def search(review, key):
            return review["locks"][key]["questions"]["joint_nat"]

        old = json.loads(self.locks.read_bytes())
        self.assertEqual(search(old, "chain")["witness"], [0, 1, 2])
        self.assertEqual(search(old, "chain")["tried"], 8)
        self.assertEqual(search(old, "six")["witness"], [0, 1, 4, 4, 1, 1])
        self.assertEqual(search(old, "six")["premises"], [True, True])
        self.assertEqual(search(old, "six")["enumeration"], "oa_5_3")
        self.assertEqual(search(old, "fourWay")["status"], "budget_exhausted")
        for name in ("cycle", "gap"):
            self.assertEqual(search(old, name)["status"], "not_found")
            self.assertEqual(search(old, name)["tried"], 125)
        self.assertEqual(search(old, "impossible")["status"], "proved_contradiction")
        self.assertEqual(search(old, "unknownCase")["status"], "undecidable")
        new = self.cli("--review-nat-max", "6", "--review-budget", "343")
        self.assertEqual(new["stale"], [])
        self.assertEqual(search(new["observed"], "gap")["witness"], [0, 1, 6])
        short = self.cli("--review-budget", "7")["observed"]
        self.assertEqual(search(short, "chain")["status"], "budget_exhausted")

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
