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
import batch_io  # noqa: E402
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

    def test_batch_io_slice_numbers_lines_across_files(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            a = Path(td) / "a.rs"
            b = Path(td) / "b.rs"
            a.write_text("\n".join(f"line_{i}" for i in range(1, 11)) + "\n", encoding="utf-8")
            b.write_text("alpha\nbeta\ngamma\n", encoding="utf-8")
            out = batch_io.slice_files([f"{a}:2-3,8-9", f"{b}:2-3"])
            self.assertIn("2 | line_2", out)
            self.assertIn("9 | line_9", out)
            self.assertNotIn("line_5", out)
            self.assertIn("2 | beta", out)

    def test_batch_io_patch_atomic_rollback_and_crlf_preservation(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            f1 = Path(td) / "one.ts"
            f2 = Path(td) / "two.ts"
            orig1 = "const x = 1;\r\nconst y = 2;\r\n"
            orig2 = "function run(a) { return a; }\n"
            f1.write_bytes(orig1.encode("utf-8"))
            f2.write_bytes(orig2.encode("utf-8"))

            # Second file fails uniqueness check -> f1 MUST remain byte-for-byte untouched!
            bad_spec = [
                {"path": str(f1), "replacements": [{"old": "const x = 1;", "new": "const x = 10;", "count": 1}]},
                {"path": str(f2), "replacements": [{"old": "nonexistent()", "new": "noop()", "count": 1}]},
            ]
            res_fail = batch_io.apply_atomic_patch(bad_spec)
            self.assertEqual(res_fail["status"], "FAIL")
            self.assertEqual(f1.read_bytes(), orig1.encode("utf-8"))
            self.assertEqual(f2.read_bytes(), orig2.encode("utf-8"))

            # Dry-run produces diff without modifying disk
            good_spec = [
                {"path": str(f1), "replacements": [{"old": "const x = 1;", "new": "const x = 10;", "count": 1}]},
                {"path": str(f2), "replacements": [{"old": "run(a)", "new": "run(b)", "count": 1}]},
            ]
            res_dry = batch_io.apply_atomic_patch(good_spec, dry_run=True)
            self.assertEqual(res_dry["status"], "PASS")
            self.assertIn("-const x = 1;", res_dry["diff"])
            self.assertEqual(f1.read_bytes(), orig1.encode("utf-8"))

            # Actual apply modifies both atomically and preserves CRLF in f1
            res_ok = batch_io.apply_atomic_patch(good_spec, dry_run=False)
            self.assertEqual(res_ok["status"], "PASS")
            self.assertEqual(res_ok["files_modified"], 2)
            self.assertEqual(f1.read_bytes(), b"const x = 10;\r\nconst y = 2;\r\n")
            self.assertEqual(f2.read_bytes(), b"function run(b) { return a; }\n")


if __name__ == "__main__":
    unittest.main()
