"""The parallel runner must account for exactly the serial discovery set."""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import run_factory_tests as suite


class CoverageTests(unittest.TestCase):
    def test_reject_missing_duplicate_skipped_and_failing_runs(self):
        first = (["one"], True, "")
        second = (["two"], True, "")
        expected = ["one", "two"]
        self.assertTrue(suite.complete(expected, [second, first]))
        for results in (
            [],
            [first],
            [first, first],
            [first, second, second],
            [first, (["two"], False, "")],
        ):
            self.assertFalse(suite.complete(expected, results))
        self.assertFalse(suite.complete([], []))
        self.assertFalse(suite.complete(["one", "one"], [first, first]))

    def test_sharding_preserves_all_names_and_regular_module_fixtures(self):
        expected = [
            "test_group.A.test_a",
            "test_group.B.test_b",
            "test_lean_design.LeanIntegrationTests.test_a",
            "test_lean_design.LeanIntegrationTests.test_b",
            "test_spec_delta.ProofTests.test_c",
        ]
        groups = suite.batches(expected)
        self.assertCountEqual([name for grp in groups for name in grp], expected)
        self.assertIn(expected[:2], groups)
        self.assertEqual(len(groups), 4)

    def test_skips_and_import_errors_fail(self):
        class Sample(unittest.TestCase):
            @unittest.skip("deliberate control")
            def test_missing(self):
                pass

        from unittest.mock import patch

        with patch.object(
            unittest.TestLoader,
            "loadTestsFromNames",
            return_value=Sample("test_missing"),
        ):
            started, success, _ = suite.execute(["test_missing"])
            self.assertEqual(len(started), 1)
            self.assertFalse(success)
        _, success, _ = suite.execute(["test_missing_factory_module_537829"])
        self.assertFalse(success)
