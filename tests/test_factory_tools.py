"""Self-tests for lean-verified-factory deterministic gate scripts."""
from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent.parent / "scripts"
sys.path.insert(0, str(SCRIPTS_DIR))

import abba_gate  # noqa: E402
import check_hygiene  # noqa: E402
import check_immutable_core  # noqa: E402
import check_lean_axioms  # noqa: E402
import eval_agent_efficiency  # noqa: E402


class TestFactoryTools(unittest.TestCase):
    def test_hygiene_detects_local_path_and_allows_clean(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "draft.md"
            p.write_text("Clean public documentation.\n", encoding="utf-8")
            self.assertEqual(check_hygiene.scan_path(p, 512, []), [])

            p.write_text("Leaked path: /Users/" + "alice/secret.txt\n", encoding="utf-8")  # hygiene:allow
            findings = check_hygiene.scan_path(p, 512, [])
            self.assertEqual(len(findings), 1)
            self.assertEqual(findings[0]["rule"], "local_home_path")

    def test_immutable_core_blocks_protected_files(self) -> None:
        hits = check_immutable_core.match_protected(
            ["src/main.rs", "spec/Core/Axioms.lean", "ci/gate.py"],
            check_immutable_core.DEFAULT_PROTECTED,
        )
        self.assertEqual(hits, ["spec/Core/Axioms.lean", "ci/gate.py"])

    def test_lean_axiom_audit_ignores_comments_and_catches_real_sorry(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "Axioms.lean").write_text(
                "-- sorry in comment is fine\naxiom approved_hw_bound : True\n",
                encoding="utf-8",
            )
            (root / "Proof.lean").write_text(
                "/- block comment sorry -/\ntheorem ok : True := trivial\n",
                encoding="utf-8",
            )
            res = check_lean_axioms.audit_lean_dir(root, {"Axioms.lean"}, allow_native_decide=False)
            self.assertEqual(res["status"], "PASS")

            (root / "Bad.lean").write_text(
                "axiom sneak : True\ntheorem broken : False := by sorry\n",
                encoding="utf-8",
            )
            res2 = check_lean_axioms.audit_lean_dir(root, {"Axioms.lean"}, allow_native_decide=False)
            self.assertEqual(res2["status"], "FAIL")
            rules = {f["rule"] for f in res2["findings"]}
            self.assertIn("unapproved_axiom", rules)
            self.assertIn("sorry_or_admit", rules)

    def test_abba_gate_higher_and_lower(self) -> None:
        res_hi = abba_gate.evaluate_abba([100.0, 102.0], [110.0, 112.0], True, min_gain_pct=5.0, max_regression_pct=1.0)
        self.assertEqual(res_hi["status"], "PASS")
        self.assertGreater(res_hi["gain_pct"], 9.0)

        res_reg = abba_gate.evaluate_abba([1.0, 1.0], [1.2, 1.2], False, min_gain_pct=0.0, max_regression_pct=1.0)
        self.assertEqual(res_reg["status"], "FAIL")

    def test_eval_agent_efficiency(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            log = Path(td) / "transcript.jsonl"
            rows = [
                {"type": "USER_INPUT", "created_at": "2026-12-07T00:00:00Z"},
                {"type": "PLANNER_RESPONSE", "model": "m1", "created_at": "2026-12-07T00:00:01Z", "output_tokens": 100, "tool_calls": [{"name": "read_file"}]},
                {"type": "GENERIC", "created_at": "2026-12-07T00:00:11Z"},
                {"type": "PLANNER_RESPONSE", "model": "m1", "created_at": "2026-12-07T00:00:12Z", "output_tokens": 200, "tool_calls": [{"name": "edit_file"}]},
                {"type": "GENERIC", "created_at": "2026-12-07T00:00:22Z"},
            ]
            log.write_text("\n".join(json.dumps(r) for r in rows) + "\n", encoding="utf-8")
            rep = eval_agent_efficiency.analyze_transcript(log)
            self.assertEqual(rep["total_planner_turns"], 2)
            self.assertEqual(rep["user_inputs"], 1)
            self.assertEqual(rep["by_model"]["m1"]["read_only_pct"], 50.0)
            self.assertEqual(rep["by_model"]["m1"]["edit_density"], 0.5)


if __name__ == "__main__":
    unittest.main()
