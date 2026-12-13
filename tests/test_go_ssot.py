"""Fail closed on stale generated files, incomplete comparisons and unrelated failures."""
import contextlib
import hashlib
import io
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import check_go_roundtrip as driver
import go_ssot as ssot


class GoSsotTests(unittest.TestCase):
    def test_ssot_requires_explicit_revision_and_repo(self):
        for args in ([], ["--repo", "."], ["--revision", "HEAD"],
                     ["--repo", ".", "--reference"], ["--repo", ".", "--revision", driver.PIN]):
            with patch.object(sys, "argv", ["check", "--ssot", "--out", "out", *args]), \
                    contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as err:
                driver.main()
            self.assertEqual(err.exception.code, 2)

    def test_ssot_refuses_incomplete_checkout_before_build(self):
        with patch.object(sys, "argv", ["check", "--ssot", "--repo", ".", "--revision", "HEAD",
                                       "--out", "out"]), patch.object(driver, "configure"), \
                patch.object(driver, "resolve_revision", return_value="0" * 40), \
                patch.object(driver, "run", return_value=""), patch.object(driver, "use_sdk") as sdk:
            with self.assertRaisesRegex(ValueError, "SSOTIr.lean"):
                driver.main()
            sdk.assert_not_called()

    def test_only_generated_tail_and_exact_go_bytes(self):
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            src = d / "src"
            schema = src / ssot.SCHEMA
            schema.parent.mkdir(parents=True)
            (src / ssot.MACHINES).parent.mkdir(parents=True)
            tail = ssot.MARKER + b"\nEND;\n"
            for name, content in (("triggers.sql", tail), ("constants_gen.go", b"const\n"),
                                  ("machines_gen.go", b"func\n")):
                (d / name).write_bytes(content)
                if name.endswith(".go"):
                    (src / "internal/policy" / name).write_bytes(content)
            for blob in (b"", tail + tail, tail + b"x", tail[:-1]):
                schema.write_bytes(blob)
                with self.assertRaisesRegex(ValueError, "trigger drift"):
                    ssot.sync_generated(src, d)
            schema.write_bytes(b"prefix\n" + tail)
            ssot.sync_generated(src, d)
            self.assertEqual(schema.read_bytes(), b"prefix\n" + tail)
            for name in ("machines_gen.go", "constants_gen.go"):
                path = d / name
                before = path.read_bytes()
                path.write_bytes(before.replace(b"\n", b"\r\n"))
                with self.assertRaisesRegex(ValueError, "drift"):
                    ssot.sync_generated(src, d)
                path.write_bytes(before)

    def test_reemission_requires_new_output_and_rejects_changed_bytes(self):
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            emitted = []

            def emit(cwd, *cmd, env):
                target = cwd / cmd[-1]
                self.assertFalse(target.exists())
                emitted.append(cmd[-1])
                target.write_text(str(len(emitted)))

            with patch.object(ssot, "run", side_effect=emit):
                with self.assertRaisesRegex(ValueError, "nondeterministic"):
                    ssot.regenerate(d, d)
            self.assertEqual(emitted, list(ssot.EMIT) * 2)

    def test_trace_locks_all_inputs_and_both_decisions(self):
        rows = "a|1\na|2\nb|1\nb|2"
        answers = "true\nfalse\ntrue\nfalse\n"
        digest = hashlib.sha256(rows.encode()).hexdigest()

        def check(x, y):
            return ssot.check_trace(x, y, {"a": 2, "b": 2}, digest)

        self.assertEqual(check(rows, answers)["a"], {"vectors": 2, "accepted": 1})
        self.assertEqual(check(rows, answers), check(rows + "\n", answers))
        for x in (rows[:-4], rows + "\na|3", rows.replace("a|2", "a|1"),
                  rows.replace("b|2", "b|3"), rows.replace("b|2", "c|2")):
            with self.assertRaises(ValueError):
                check(x, answers)
        for y in (answers[5:], answers + "true", answers.replace("true", "1"),
                  "true\ntrue\nfalse\nfalse", ""):
            with self.assertRaises(ValueError):
                check(rows, y)

    def test_replay_rejects_skipped_or_missing_go_tests(self):
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            log = "".join(f"--- PASS: {name} (0s)\n" for name in ssot.TESTS)
            log += "496 peer vectors agree\n634 approval SSOT vectors agree 3-way\n"
            for i, bad in enumerate((log.replace(ssot.PEER, "Other"), log + "--- SKIP: other",
                                     log.replace("634", "633"), log + log)):
                with patch.object(ssot, "store_tests", return_value=bad), self.assertRaises(ValueError):
                    ssot.replay(d, d, d, d / str(i))

    def test_negative_must_fail_one_specific_theorem(self):
        error = "Bridge.lean:18:4: error: Tactic `rfl` failed: The left-hand side\n"
        reports = [f"'{name}' depends on axioms: [propext, Quot.sound]" for name in ssot.NAMES]
        target = ssot.NAMES[0]
        log = error + "\n".join(reports).replace("propext", "sorryAx", 1)
        ssot.reject_proof(log, target)
        for bad in (log.replace("rfl", "simp"), log.replace("sorryAx", "propext"),
                    log.replace(target, ssot.NAMES[1]), log + "\ntimeout", error + log,
                    log.replace("propext", "sorryAx"), log.replace("propext", "otherAx")):
            with self.assertRaises(ValueError):
                ssot.reject_proof(bad, target)

    def test_runtime_rejection_needs_exact_operation(self):
        for label, test, diagnostic in (
            ("update", ssot.PEER, "update|x|y|true|true Go=false SQL=<nil>"),
            ("role", ssot.APPROVAL, "role INSERT mismatch (x): go=false sqlErr=<nil>"),
            ("sql_update", ssot.APPROVAL, "role UPDATE mismatch (x): go=false sqlErr=<nil>"),
        ):
            log = f"    test.go:17: {diagnostic}\n--- FAIL: {test} (0s)\n"
            ssot.reject_runtime(log, test, label)
            for bad in (log.replace(test, "Other"), log.replace("false", "true"),
                        log.replace(diagnostic, "compilation failed"), log + "timeout", log + "panic: x"):
                with self.assertRaises(ValueError):
                    ssot.reject_runtime(bad, test, label)
        with self.assertRaises(ValueError):
            ssot.reject_runtime(log.replace("UPDATE", "INSERT"), ssot.APPROVAL, "sql_update")

    def test_numeric_retry_manifest_matches_server(self):
        trace = [["0 1 3 true false", "true 1 2"], ["1 1 2 true false", "false 1 2"],
                 ["1 1 2 true true", "true 2 2"], ["2 1 2 true true", "false 2 2"]]
        report = {"roundtrip": {"sha256": {"vectors.txt": "a" * 64}},
                  "reservation": {"sha256": {"vectors.txt": "b" * 64}, "retry_steps": trace}}
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            files = driver.expected_files(report, d)
            self.assertEqual(files["retry.txt"], "a6a7c88a89f12187a3ed5045f7b96a378527b36d6b92396995646ced2d505a17")
            driver.manifest(d, "expected.sha256", files)
            text = (d / "expected.sha256").read_text()
            self.assertEqual(driver.check_shared(text, files), 3)
            with self.assertRaises(ValueError):
                driver.check_shared(text.replace("retry.txt", "../retry.txt"), files)
            trace[0][1] = "false 1 2"
            with self.assertRaises(ValueError):
                driver.check_shared(text, driver.expected_files(report, d))
            trace.pop()
            with self.assertRaises(ValueError):
                driver.expected_files(report, d)


if __name__ == "__main__":
    unittest.main()
