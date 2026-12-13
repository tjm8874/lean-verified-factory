"""Validation for the optional CI timing report, using only small synthetic records."""

import sys
import unittest
from pathlib import Path

sys.path.insert(
    0, str(Path(__file__).resolve().parents[1] / "examples/requirement-review")
)
import measure_gates as bench


def samples():
    rows = []
    pos = 0
    for change, block in bench.BLOCKS:
        for arm in block:
            pos += 1
            for phase in bench.PHASES:
                rows.append(
                    {
                        "position": pos,
                        "change": change,
                        "phase": phase,
                        "arm": arm,
                        "total_ns": 1_000_000,
                        "source": change,
                        "gates_ok": True,
                        "report": "equal" if arm == "B" else None,
                    }
                )
    return rows


class GateTimingTests(unittest.TestCase):
    def test_each_comparison_forms_three_abba_blocks(self):
        rows = samples()
        self.assertEqual(len(rows), 36)
        for change, block in bench.BLOCKS:
            self.assertEqual(block.replace("C", ""), "ABBA", change)
            self.assertEqual(block.replace("A", ""), "CBBC", change)
        self.assertEqual(bench.summarize(rows)["normal_reports"], 12)

    def test_each_median_is_separate_and_rounding_does_not_grant_a_pass(self):
        rows = samples()
        for row in rows:
            if row["arm"] == "B":
                row["total_ns"] = 1_100_000 if row["phase"] == "first" else 1_100_001
            elif row["arm"] == "C":
                row["total_ns"] = 1_100_000
        next(row for row in rows if row["arm"] == "B")["total_ns"] *= 100
        result = bench.summarize(rows)["timings"]
        self.assertTrue(result["first"]["vs_v015"]["within_10_percent"])
        self.assertFalse(result["rerun"]["vs_v015"]["within_10_percent"])
        self.assertTrue(result["rerun"]["vs_v018_without_report"]["within_10_percent"])

    def test_failed_or_missing_work_is_not_a_faster_result(self):
        for key, value in (("report", "error"), ("report", None), ("gates_ok", False)):
            rows = samples()
            next(row for row in rows if row["arm"] == "B")[key] = value
            summary = bench.summarize(rows)
            self.assertFalse(summary["valid"])
            self.assertIsNone(
                summary["timings"]["first"]["vs_v015"]["within_10_percent"]
            )

    def test_alerts_and_gate_stops_are_independent(self):
        rows = samples()
        next(row for row in rows if row["arm"] == "B")["report"] = "stronger"
        summary = bench.summarize(rows)
        self.assertEqual(summary["false_alerts"], 1)
        self.assertEqual(summary["gate_failures"]["B"], 0)
        self.assertEqual(summary["report_errors"], 0)
        self.assertTrue(summary["report_only"])

    def test_reject_missing_reordered_or_mismatched_inputs(self):
        rows = samples()
        for bad in (rows[:-1], rows[::-1], rows + rows[:1]):
            with self.assertRaises(ValueError):
                bench.summarize(bad)
        for field, value in (("source", "other"), ("total_ns", 0), ("total_ns", True)):
            rows = samples()
            rows[1][field] = value
            with self.assertRaises(ValueError):
                bench.summarize(rows)

    def test_gate_evidence_requires_full_execution(self):
        log = "\n".join(
            [
                *(f"=== [Gate {i}]" for i in range(1, 6)),
                "Build completed successfully",
                "LEAN AXIOM AUDIT PASS (4 files, 466 declarations, 0 violations)",
                "SPEC FAITHFULNESS PASS",
                "IMMUTABLE CORE PASS",
                "ENV CHECK PASS: 98 theorems",
                "Factory suite ran 169/169 tests in 25s",
                "FULL SUITE PASS",
                "GUARD MUTATION PASS (3/3 killed, 0 survived)",
                "ABBA PASS:",
                "HYGIENE PASS",
                "ALL CONFIGURED GATES PASSED.",
            ]
        )
        self.assertTrue(bench.gate_evidence(log, "B"))
        for value in (
            "ABBA PASS:",
            "98 theorems",
            "Gate 1",
            "169/169",
            "466 declarations",
        ):
            self.assertFalse(bench.gate_evidence(log.replace(value, ""), "B"))
        for extra in ("OK (skipped=1)", "... skipped 'toolchain'", "skipping Gate 1"):
            self.assertFalse(bench.gate_evidence(log + "\n" + extra, "B"))


if __name__ == "__main__":
    unittest.main()
