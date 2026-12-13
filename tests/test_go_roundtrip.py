"""Fast checks for the Go-only driver. The actual SDK run is in docs/GO_ROUNDTRIP.md."""
import contextlib
import io
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import check_go_roundtrip as driver
import go_examples as examples
import go_leanrein as rein
import go_roundtrip as tools


class GoRoundtripTests(unittest.TestCase):
    def setUp(self):
        self.ref = json.loads((tools.LOCK / "expected.json").read_text())
        self.report = {stage: {"sha256": dict(self.ref[key])} for key, stage, _ in driver.STAGES}
        self.report["leanrein"]["revision"] = tools.PIN

    def test_reference_scope(self):
        counts = driver.reference_check(self.report, self.ref)
        self.assertEqual(counts, {"17": 6, "18": 8, "19": 11})
        for key, stage, _ in driver.STAGES:
            for name, value in self.ref[key].items():
                source = ROOT / "examples" / stage / name
                if source.is_file():
                    self.assertEqual(tools.sha(source), value, name)

    def test_missing_reference_or_replaced_hash(self):
        del self.report["reservation"]["sha256"]["Model.lean"]
        with self.assertRaisesRegex(ValueError, "drift"):
            driver.reference_check(self.report, self.ref)
        del self.ref["18"]["Model.lean"]
        with self.assertRaisesRegex(ValueError, "coverage"):
            driver.reference_check(self.report, self.ref)

    def test_reference_revision_and_drift(self):
        self.report["leanrein"]["revision"] = "other"
        with self.assertRaisesRegex(ValueError, "revision"):
            driver.reference_check(self.report, self.ref)
        self.report["leanrein"]["revision"] = tools.PIN
        self.report["roundtrip"]["sha256"][examples.POLICY] = "changed"
        with self.assertRaisesRegex(ValueError, "drift"):
            driver.reference_check(self.report, self.ref)

    def test_invalid_revision_before_any_command(self):
        with patch.object(tools, "run") as run:
            for ref in ("abc", "main", "a" * 39, "0" * 41, "--help", "../src", "g" * 40):
                with self.assertRaises(ValueError):
                    tools.resolve_revision(ROOT, ref)
            run.assert_not_called()

    def test_reference_cannot_silently_degrade(self):
        for args in ([], ["--repo", ".", "--revision", "HEAD"]):
            with patch.object(sys, "argv", ["check", "--out", "out", "--reference", *args]), \
                    contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as err:
                driver.main()
            self.assertEqual(err.exception.code, 2)

    def test_archive_uses_resolved_head_not_worktree(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            tools.run(repo, "git", "init", "-q")
            (repo / "go.mod").write_text("module github.com/tjm8874/LeanRein\n")
            tools.run(repo, "git", "add", "go.mod")
            tools.run(repo, "git", "-c", "user.name=test", "-c", "user.email=test@example.org",
                      "commit", "--no-gpg-sign", "-qm", "fixture")
            revision = tools.resolve_revision(repo, "HEAD")
            (repo / "go.mod").write_text("uncommitted")
            d = repo / "trial"
            d.mkdir()
            src = rein.archive(repo, revision, d)
            self.assertIn("LeanRein", (src / "go.mod").read_text())
            self.assertEqual((repo / "go.mod").read_text(), "uncommitted")

    def test_shared_exact_set_and_no_paths_from_manifest(self):
        for stage in ("roundtrip", "reservation"):
            self.report[stage]["sha256"].update({"lib.rs": "0" * 64, "main.rs": "1" * 64})
        files = driver.shared_files(self.report)
        self.assertEqual(len(files), 12)
        lines = [f"{v}  {k}\n" for k, v in files.items()]
        text = "".join(reversed(lines))
        self.assertEqual(driver.check_shared(text, files), 12)
        for bad in (text + lines[0], text.replace(lines[0], ""), text.replace("roundtrip", "../x"),
                    text.replace("0" * 64, "1" * 64), text + "oops", ""):
            with self.assertRaises(ValueError):
                driver.check_shared(bad, files)

    def test_manifest_cannot_compare_the_run_with_itself(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "evidence"
            for flag, name in (("--shared", "shared.sha256"), ("--cuda-expected", "expected.sha256")):
                args = ["check", "--out", str(out), flag, str(out / name)]
                with patch.object(sys, "argv", args), patch.object(driver, "configure") as configure, \
                        self.assertRaises(FileNotFoundError):
                    driver.main()
                configure.assert_not_called()
                self.assertFalse(out.exists())

    def test_axioms_missing_duplicate_and_unapproved(self):
        good = "'goal' does not depend on any axioms\n"
        standard = "'goal' depends on axioms: [propext, Quot.sound]"
        self.assertEqual(tools.audit_axioms(good, ["goal"], ["goal"]), {"goal": []})
        self.assertEqual(tools.audit_axioms(standard, ["goal"], [])["goal"], ["propext", "Quot.sound"])
        with self.assertRaises(ValueError):
            tools.audit_axioms(standard, ["goal"], ["goal"])
        for log in ("", good * 2, standard[:-1] + ", sorryAx]", good + standard, good.strip() + "!"):
            with self.assertRaises(ValueError):
                tools.audit_axioms(log, ["goal"], [])

    def test_proof_rejection_must_name_expected_failed_equality(self):
        error = "Bridge.lean:18:2: error: Tactic `rfl` failed: The left-hand side\n  Policy.Fits x y"
        with patch.object(tools, "run") as run:
            run.return_value = error
            tools.reject_bridge(ROOT, ROOT, "Policy.Fits", ROOT / "unused")
            for msg in ("missing compiler", error + "\ntimeout", error.replace("Fits", "FitsOther"),
                        error.replace("Bridge", "Other"), error.replace("error:", "warning:")):
                run.return_value = msg
                with self.assertRaisesRegex(ValueError, "unexpected proof failure"):
                    tools.reject_bridge(ROOT, ROOT, "Policy.Fits", ROOT / "unused")

    def test_wrong_exit_code_fails_even_with_diagnostic(self):
        for rc in (0, -9, 2):
            with patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], rc, "x", "")):
                with self.assertRaises(RuntimeError):
                    tools.run(ROOT, "lean", expected=1)

    def test_reject_vector_omissions_duplicates_or_bad_columns(self):
        good = [f"{pair} 0 false 0" for pair in examples.matrix(False)]
        self.assertEqual(len(examples.oracle("\n".join(good), False)), 81)
        for rows in (good[:-1], good + good[:1], good[1:] + good[-1:], good[1:] + ["1 2"], good[1:] + ["3 3 0 false 0"]):
            with self.assertRaises(ValueError):
                examples.oracle("\n".join(rows), False)

    def test_short_or_long_native_output_is_not_a_mutation(self):
        with tempfile.TemporaryDirectory() as tmp:
            for output in ("", "x\ny\n", "bad", "1 true 4294967296", "0 true 0 extra"):
                with patch.object(examples, "run", side_effect=["", output]), self.assertRaises(ValueError):
                    examples.differences(Path(tmp), {"input": "x"})

    def test_retry_feeds_actual_output_back(self):
        values = {"0 1 3 true false": "true 1 2", "1 1 2 true false": "false 1 2",
                  "1 1 2 true true": "true 2 2", "2 1 2 true true": "false 2 2"}
        with patch.object(examples, "run", side_effect=list(values.values())) as run:
            self.assertEqual(len(examples.retry(ROOT, values)), 4)
            self.assertEqual([c.kwargs["data"].strip() for c in run.call_args_list], list(values))

    def test_leanrein_unique_inputs(self):
        amounts = [0, 1, 2, 3, 40, 60, 61, 100, 101, 2**63 - 2, 2**63 - 1]
        rows = [f"B {c} {u} {r} false" for c, u, r in product(amounts, repeat=3)]
        rows.extend(f"A {i} true" for i in range(128))
        self.assertEqual(rein.counts("\n".join(rows)), (1331, 128))
        for i in (0, -1):
            copy = rows[:]
            copy[i] = copy[i + 1 if i == 0 else -2]
            with self.assertRaises(ValueError):
                rein.counts("\n".join(copy))

    def test_mutant_restored_even_on_exception(self):
        with tempfile.TemporaryDirectory() as tmp:
            code = Path(tmp) / "policy.go"
            code.write_bytes(b"x <= y\r\n")
            with self.assertRaises(RuntimeError), rein.mutated(code, "<=", "<"):
                self.assertEqual(code.read_bytes(), b"x < y\r\n")
                raise RuntimeError("interrupted")
            self.assertEqual(code.read_bytes(), b"x <= y\r\n")

    def test_external_overrides_are_disabled(self):
        with patch.dict(os.environ, {"GOFLAGS": "-tags=bad", "GONOPROXY": "*", "GIT_DIR": "elsewhere"}):
            tools.configure(offline=True)
            self.assertEqual(os.environ["GOFLAGS"], "")
            self.assertEqual(os.environ["GOPROXY"], "off")
            self.assertEqual(os.environ["GONOPROXY"], "none")
            self.assertEqual(os.environ["GOTOOLCHAIN"], "local")
            self.assertNotIn("GIT_DIR", os.environ)


if __name__ == "__main__":
    unittest.main()
