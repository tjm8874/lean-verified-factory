"""Real Lean executions for the pre-specification decision gate (#60)."""

import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
GATE = ROOT / "scripts/check_spec_clarification.py"
FIXTURE = ROOT / "examples/spec-clarification"
sys.path.insert(0, str(GATE.parent))
import check_spec_clarification as gate


class Contract(unittest.TestCase):
    def test_inputs_are_ordered_bounded_seeded_and_include_neighbors(self):
        value = json.loads((FIXTURE / "topics.json").read_bytes())
        value["topics"][0]["boundaries"] = [5000]
        vectors = gate.inputs(value)
        self.assertEqual(vectors, gate.inputs(value))
        points = vectors["limit"]
        self.assertEqual(points, sorted(set(points)))
        self.assertTrue({0, 1, 4999, 5000, 5001, 999999, 1000000} <= set(points))
        self.assertEqual(vectors["retry"], list(range(11)))
        value["seed"] += 1
        self.assertNotEqual(points, gate.inputs(value)["limit"])

    def test_fail_closed_manifest(self):
        for field, invalid in (
            ("boundaries", [-1]),
            ("maximum", True),
            ("id", "retry"),
            ("id", "../x"),
            ("id", "a\n#eval 1"),
            ("question", ""),
        ):
            with self.subTest(field=field, invalid=invalid):
                value = json.loads((FIXTURE / "topics.json").read_bytes())
                value["topics"][0][field] = invalid
                with self.assertRaises(ValueError):
                    gate.inputs(value)


@unittest.skipUnless(shutil.which("lean"), "requires Lean 4")
class Clarification(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name) / "spec"
        shutil.copytree(FIXTURE, self.root)
        self.ledger = self.root / "answers.json"
        self.target = self.root / "Resolved.lean"

    def cli(self, expected, *args):
        result = subprocess.run(
            [sys.executable, GATE, self.root, *args], capture_output=True, check=False
        )
        self.assertEqual(result.returncode, expected, result.stderr or result.stdout)
        return json.loads(result.stdout)

    def test_two_witnesses_no_false_alarm_and_reproducible_resolution(self):
        self.ledger.unlink()
        self.target.unlink()
        report = self.cli(1, "--emit")
        self.assertEqual(report, self.cli(1))
        self.assertEqual(report["status"], "blocked")
        limit, zero, retry = report["topics"]
        self.assertEqual(
            (limit["input"], limit["A"], limit["B"]), (10, "allow", "deny")
        )
        self.assertEqual((zero["input"], zero["A"], zero["B"]), (0, None, "wait"))
        self.assertEqual(retry["status"], "equal_on_domain")
        self.assertNotIn("input", retry)
        self.assertFalse(self.target.exists())
        partial = self.cli(1, "--record", "limit=A", "--emit")
        self.assertEqual(partial["topics"][1]["status"], "pending")
        self.assertFalse(self.target.exists())
        complete = self.cli(0, "--record", "zero=B", "--emit")
        self.assertEqual(complete, self.cli(0))
        for path in (self.ledger, self.target):
            self.assertEqual(path.read_bytes(), (FIXTURE / path.name).read_bytes())
        self.assertEqual(self.cli(1, "--record", "limit=B")["status"], "drift")
        self.cli(0, "--emit")
        spec = self.target.read_text()
        self.assertIn("Candidates.limitB", spec)
        self.assertNotIn("Candidates.limitA", spec)

    def test_answers_cannot_be_reused_after_edit_or_evidence_tampering(self):
        answers = json.loads(self.ledger.read_bytes())
        answers["limit"]["input"] = 9
        self.ledger.write_bytes(gate.encoded(answers))
        self.assertEqual(self.cli(1)["topics"][0]["status"], "stale")
        candidates = self.root / "Candidates.lean"
        candidates.write_text(candidates.read_text().replace("≤ 10", "≤ 12"))
        report = self.cli(1, "--emit")
        self.assertEqual(report["status"], "blocked")
        self.assertEqual(report["topics"][1]["status"], "stale")

    def test_sampled_agreement_is_not_proof_and_invalid_lean_is_not_a_witness(self):
        manifest = self.root / "topics.json"
        data = json.loads(manifest.read_bytes())
        data["topics"] = [dict(data["topics"][2], maximum=1000000)]
        manifest.write_bytes(gate.encoded(data))
        self.ledger.unlink()
        report = self.cli(1)
        self.assertEqual(report["topics"][0]["status"], "inconclusive")
        self.assertNotIn("input", report["topics"][0])
        with self.assertRaisesRegex(ValueError, "distinguishing input"):
            gate.check(self.root, ["retry=A"])
        (self.root / "Candidates.lean").write_text("def bad : Nat := false\n")
        with self.assertRaises(ValueError):
            gate.check(self.root, emit=True)

    def test_bounded_proof_requires_the_whole_result_and_no_stale_answer(self):
        self.target.unlink()
        self.ledger.unlink()
        manifest = self.root / "topics.json"
        plan = json.loads(manifest.read_bytes())
        plan["topics"] = [dict(plan["topics"][2], maximum=1000000)]
        manifest.write_bytes(gate.encoded(plan))
        candidates = self.root / "Candidates.lean"
        original = candidates.read_text()
        pending = self.cli(1, "--emit")["topics"][0]
        self.assertEqual((pending["tested"], pending["status"]), (322, "inconclusive"))
        self.assertFalse(self.target.exists())
        with patch.object(gate, "lean", side_effect=subprocess.TimeoutExpired("lean", 45)):
            self.assertIsNone(gate.prove_agreement(self.root, "retry", 1000000))
        self.assertFalse(self.target.exists())
        (self.root / "Agreement.lean").unlink()
        proof = self.cli(0, "--emit", "--prove")
        self.assertEqual(proof, self.cli(0, "--prove"))
        row = proof["topics"][0]
        self.assertEqual((row["status"], row["choice"], row["exhaustive"]), ("proved_equal", "A", False))
        self.assertIn(row["proof_sha256"], self.target.read_text())
        self.target.unlink()
        self.ledger.write_text('{"retry": {}}')
        self.assertEqual(self.cli(1, "--prove", "--emit")["topics"][0]["status"], "stale")
        self.ledger.unlink()
        candidates.write_text(original + "\naxiom unapproved : True\n")
        self.assertEqual(self.cli(1, "--prove", "--emit")["topics"][0]["status"], "inconclusive")
        candidates.write_text(original.replace("some (if n < 3", "if n = 500000 then none else some (if n < 3"))
        for args in ((), ("--prove",)):
            self.assertEqual(self.cli(1, "--emit", *args)["topics"][0], pending)
        plan["topics"][0]["boundaries"].append(500000)
        manifest.write_bytes(gate.encoded(plan))
        row = self.cli(1, "--prove", "--emit")["topics"][0]
        self.assertEqual((row["status"], row["input"], row["A"], row["B"]), ("pending", 500000, "stop", None))
        self.assertFalse(self.target.exists())
