"""Evidence replay, mutations and a real #60 handoff for the optional #67 audit."""

from collections import Counter
from fractions import Fraction
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_spec_grading.py"
LEDGER = ROOT / "examples/spec-grading/cases.json"
FIXTURE = ROOT / "examples/spec-clarification"
sys.path.insert(0, str(SCRIPT.parent))
import check_spec_grading as grading


class Grading(unittest.TestCase):
    def setUp(self):
        self.cases = json.loads(LEDGER.read_bytes())

    def test_wrong_reference_mixed_into_known_cases(self):
        original = self.cases[0]
        # Mutate only the oracle of a correct candidate. Keep the requirement fixed.
        planted = dict(original, id="planted", candidate=original["reference"],
                       reference=["s1", "s1"])
        report = grading.audit([original, planted])
        failure, fault = report["cases"]
        self.assertEqual(failure["action"], "reject_candidate")
        self.assertEqual(fault["classification"], "reference_error")
        self.assertEqual(fault["action"], "human_issue_review")
        self.assertEqual(report["causes_by_date"][original["date"]]["missing_key"], 2)

    def test_evidence_is_mandatory_and_cannot_supply_own_verdict(self):
        first = self.cases[0]
        for field in grading.FIELDS:
            with self.subTest(field=field), self.assertRaises(ValueError):
                grading.audit([{k: v for k, v in first.items() if k != field}])
        for fields in (
            {"depth": True}, {"depth": 0}, {"domain": " "}, {"requirement": ""},
            {"source": "main"}, {"input": None}, {"date": "2026-02-30"},
            {"allowed": ["neither"]}, {"candidate": first["reference"]},
            {"cause": "unknown"}, {"classification": "alternative"},
        ):
            with self.subTest(fields=fields), self.assertRaises(ValueError):
                grading.audit([{**first, **fields}])
        for cases in ([], [first, first], self.cases):
            with self.assertRaises(ValueError):
                grading.audit(cases)

    def test_malformed_ledger_cli(self):
        with tempfile.TemporaryDirectory() as tmp:
            ledger = Path(tmp) / "bad.json"
            ledger.write_text('[{"id":"x","id":"y"}]')
            proc = subprocess.run([sys.executable, SCRIPT, ledger], capture_output=True)
            self.assertEqual(proc.returncode, 2)
            self.assertIn(b"duplicate key", proc.stderr)
            self.assertFalse(proc.stdout)

    def test_sonic_residual_is_above_midpoint(self):
        row = next(c for c in self.cases if c["id"] == "sonic-bf16")
        values = [Fraction(2) ** int(x.split("^")[1]) * (-1 if x.startswith("-") else 1)
                  if "^" in x else Fraction(x) for x in row["input"]["x"]]
        total = sum(w * x for w, x in zip(row["input"]["weights"], values))
        scaled = total * 128
        self.assertEqual(scaled - Fraction(257, 2), Fraction(1, 2**47))
        self.assertEqual(row["allowed"], [[hex(0x3f00 + round(scaled)), False]])

    @unittest.skipUnless(shutil.which("lean"), "requires Lean 4")
    def test_replay_and_resolve_both_handoffs(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            for name in ("Candidates.lean", "topics.json"):
                shutil.copy(FIXTURE / name, directory)
            command = [sys.executable, SCRIPT, LEDGER, "--clarification-dir", directory]
            first = subprocess.check_output(command)
            self.assertEqual(first, subprocess.check_output(command))
            report = json.loads(first)
            self.assertEqual(report["classifications"], {
                "alternative": 2, "candidate_failure": 1, "reference_error": 3,
            })
            self.assertEqual(report["scope"], "witness_only")
            self.assertEqual(len(report["cases"]), len(self.cases))
            for case, row in zip(self.cases, report["cases"]):
                self.assertEqual({key: row[key] for key in case}, case)
            self.assertEqual(set(report["causes_by_date"]), {r["date"] for r in self.cases})
            for day, counts in report["causes_by_date"].items():
                expected = Counter(r["cause"] for r in self.cases if r["date"] == day)
                self.assertEqual(+Counter(counts), expected)
            pending = [r for r in report["cases"] if r["action"] == "clarify"]
            self.assertEqual([r["clarification"]["input"] for r in pending], [10, 0])
            self.assertTrue(all(r["clarification"]["gate"] == "blocked" for r in pending))
            self.assertFalse((directory / "answers.json").exists())
            grading.clarification.check(directory, ["limit=A", "zero=B"], emit=True)
            decided = grading.audit(self.cases, directory)
            ready = [r for r in decided["cases"] if r["action"] == "rescore_after_decision"]
            self.assertEqual([r["clarification"]["choice"] for r in ready], ["A", "B"])
            tampered = dict(self.cases[1], input=9)
            with self.assertRaisesRegex(ValueError, "evidence mismatch"):
                grading.audit([tampered], directory)


if __name__ == "__main__":
    unittest.main()
