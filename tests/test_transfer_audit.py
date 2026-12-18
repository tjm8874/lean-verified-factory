"""Gate 3 differential tests with freshly compiled programs, no saved receipts."""

import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import check_transfer_audit as transfer


class TransferTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        work = tempfile.TemporaryDirectory()
        cls.addClassCleanup(work.cleanup)
        cls.lean, cls.go = transfer.build(Path(work.name))
        cls.manifest = transfer.parse_manifest((transfer.QUOTA / "lean-native.json").read_bytes())
        cls.fixture = cls.lean.with_name("original.txt").read_text()

    def test_deterministic_domains_and_both_mutation_directions(self):
        sample = transfer.vectors(59, 64, self.manifest, self.fixture)
        self.assertEqual(sample, transfer.vectors(59, 64, self.manifest, self.fixture))
        self.assertNotEqual(sample, transfer.vectors(60, 64, self.manifest, self.fixture))
        self.assertIn((transfer.MAX, 1), sample[0]["words"])
        self.assertIn((7, 3, 9), sample[0]["quota"])
        self.assertIn((7, 4, 11), sample[0]["quota"])
        report = transfer.audit(self.lean, self.go, 59, 64, True)
        self.assertTrue(report["passed"], report)
        self.assertEqual(
            [r["rule"] for r in report["rules"]], ["Quota.fits", "Add", "Fits", "Remaining"]
        )
        for rule in report["rules"]:
            self.assertIsNone(rule["counterexample"])
            self.assertGreater(rule["seeded_cases"], 0)
            self.assertEqual(rule["kill_rate"], 1)
            for m in rule["mutations"]:
                self.assertNotEqual(m["witness"]["lean"], m["witness"]["go"])
        for side in ("lean", "go"):
            self.assertEqual(report["mutation_summary"][side]["killed"], 6)

    def test_hardcoded_limit_passes_old_probes_but_fails_both_new_boundaries(self):
        for item in self.manifest["probes"]:
            observed = transfer.execute(self.go, "quota", "limit10", [item["args"]])
            self.assertEqual(
                observed, (item["exit"], item["stdout"].encode(), item["stderr"].encode())
            )
        args = [(7, 3, 9), (7, 4, 11)]
        self.assertEqual(transfer.rows(self.lean, "quota", "base", args), [["deny"], ["allow"]])
        self.assertEqual(transfer.rows(self.go, "quota", "limit10", args), [["allow"], ["deny"]])

    def test_faulty_implementation_returns_concrete_counterexample(self):
        execute = transfer.execute

        def fixed(binary, domain, mode, cases):
            if binary == self.go and domain == "quota":
                mode = "limit10"
            return execute(binary, domain, mode, cases)

        with patch.object(transfer, "execute", fixed):
            result = transfer.audit(self.lean, self.go, 59, 4, False)
        self.assertFalse(result["passed"])
        witness = result["rules"][0]["counterexample"]
        self.assertEqual(witness, {"input": [0, 1, 0], "lean": "deny", "go": "allow"})

    def test_silent_harness_ignoring_mutation_is_rejected(self):
        execute = transfer.execute

        def ignored(binary, domain, mode, cases):
            return execute(binary, domain, "base", cases)

        with patch.object(transfer, "execute", ignored):
            result = transfer.audit(self.lean, self.go, 59, 4, True)
        self.assertFalse(result["passed"])
        for side in ("go", "lean"):
            self.assertEqual(result["mutation_summary"][side]["killed"], 0)
        with self.assertRaisesRegex(ValueError, "separate"):
            transfer.audit(self.lean, self.lean, 59, 4, True)

    def test_invalid_executions_never_count_as_kills(self):
        for invalid in [
            (1, b"allow\n", b""),
            (0, b"", b""),
            (0, b"allow\n", b"stderr"),
            (0, b"deny", b""),
            (0, b"allow\ndeny\n", b""),
        ]:
            with (
                patch.object(transfer, "execute", return_value=invalid),
                self.assertRaises(ValueError),
            ):
                transfer.rows(self.lean, "quota", "strict", [(0, 0, 0)])


if __name__ == "__main__":
    unittest.main()
