"""Quota proof stability, using the actual Lean compiler and a frozen source fixture."""

import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import check_quota_reuse as quota


class ProofReuse(unittest.TestCase):
    def test_fixed_matrix(self):
        report = quota.audit()
        self.assertTrue(report["passed"], report)
        self.assertEqual(report["eligible"], 3)
        self.assertEqual(report["reused"], {"legacy": 0, "stable": 3})
        self.assertEqual(report["cases"]["strict"]["witness"], [0, 1, 1])

    def test_freeze_preserves_boundary_statement_and_proof(self):
        data = quota.POLICY.read_bytes()
        for anchor in ("theorem boundary", "↔", "  simp "):
            with self.assertRaises(ValueError):
                quota.templates(data.replace(anchor.encode(), b"changed", 1))
        for template in quota.templates(data).values():
            for body in quota.REWRITES.values():
                trial = quota.rewrite(template, body)
                self.assertEqual(template.split("theorem", 1)[1], trial.split("theorem", 1)[1])

    def test_unproved_and_malformed_are_not_counterexamples(self):
        definition = quota.POLICY.read_text().split("theorem fits_iff")[0]
        with tempfile.TemporaryDirectory() as tmp:
            folder = Path(tmp)
            # Different at (1,1,1), but not at our only tested witness (0,1,1).
            self.assertEqual(quota.classify(folder, definition, "request ≤ limit + used"), "unproved")
            with self.assertRaises(RuntimeError):
                quota.classify(folder, definition, "missingDefinition")
