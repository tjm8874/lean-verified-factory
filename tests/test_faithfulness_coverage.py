"""Regression coverage for the two zero-work successes found during issue #31."""

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from test_lean_env_audit import ROOT, TOOLCHAIN, has_toolchain

sys.path.insert(0, str(ROOT / "scripts"))
import check_lean_spec_faithfulness as spec

PROOFS = """theorem tight (n : Nat) (h : n ≤ 9) : n < 10 := by omega
theorem redundant (n : Nat) (_h : n ≤ 9) : n ≤ n + 1 := Nat.le_succ n
"""


class CoverageTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.source = self.root / "Study.lean"
        self.source.write_text(PROOFS)
        self.lock = self.root / "locks.json"

    def cli(self, script, *args, code=0):
        proc = subprocess.run(
            [sys.executable, str(ROOT / "scripts" / script), str(self.root), *args],
            text=True,
            capture_output=True,
            check=False,
            timeout=90,
        )
        self.assertEqual(proc.returncode, code, proc.stdout + proc.stderr)
        return proc.stdout

    def generate(self):
        self.cli("check_theorem_locks.py", "--locks", str(self.lock), "--generate")
        return json.loads(self.lock.read_text())

    def test_v1_and_legacy_select_the_same_guards(self):
        data = self.generate()
        for obj in (
            data,
            {"theorems": ["tight", {"name": "redundant"}]},
            {"tight": "old", "redundant": "old"},
        ):
            self.lock.write_text(json.dumps(obj))
            result = spec.run_spec_premise_mutation(
                self.root, self.lock, lambda s, _: "(h : n ≤ 9)" in s
            )
            self.assertEqual(result["status"], "FAIL", result)
            self.assertEqual(result["total_mutants"], 2)
            self.assertEqual((result["killed"], result["survived"]), (1, 1))

    def test_malformed_empty_unknown_stale_and_partial_scope_fail(self):
        data = self.generate()
        entry = data["locks"][0]
        for value in (
            None,
            "{",
            "{}",
            "[]",
            '{"locks":[]}',
            '{"theorems":[]}',
            '{"theorems":{"tight":"x","unknown":"x"}}',
            '{"theorems":123}',
            '{"theorems":["tight"],"theorems":["redundant"]}',
            '{"theorems":[{}]}',
            '{"schema_version":"unknown","locks":[]}',
            json.dumps({"locks": [entry, entry]}),
            json.dumps(dict(data, theorems=["tight"])),
            json.dumps({"locks": [dict(entry, statement_sha256="a" * 64)]}),
            json.dumps({"locks": [dict(entry, file="Other.lean")]}),
            json.dumps({"locks": [dict(entry, theorem="missing")]}),
        ):
            with self.subTest(value=value):
                if value is None:
                    self.lock.unlink(missing_ok=True)
                else:
                    self.lock.write_text(value)
                r = spec.run_spec_premise_mutation(
                    self.root, self.lock, lambda s, _: s == PROOFS
                )
                self.assertEqual(r["status"], "FAIL", r)
                self.assertTrue(r["detail"])
                result = json.loads(
                    self.cli(
                        "check_theorem_locks.py",
                        "--locks",
                        str(self.lock),
                        "--json",
                        code=1,
                    )
                )
                self.assertEqual(result["status"], "FAIL")

    def test_no_supported_binder_is_not_a_kill(self):
        self.source.write_text(
            "/-\ntheorem ghost (h : False) : False := h\n-/\ntheorem real : True := trivial\n"
        )
        self.generate()
        result = spec.run_spec_premise_mutation(
            self.root, self.lock, lambda *_: self.fail("unexpected execution")
        )
        self.assertEqual(result["status"], "NOT_APPLICABLE", result)
        self.assertEqual(result["without_supported_guard"], ["real"])
        self.assertEqual(result["theorems_selected"], 1)
        self.assertEqual(result["total_mutants"], 0)

    def test_unicode_and_comments_preserve_exact_mutation(self):
        text = "/-\ntheorem ghost (h : False) : False := h\n-/\n" + (
            "theorem «上限» (n : Nat) /- inline -/ (h : n ≤ 9) : n < 10 := by omega\n"
        )
        self.source.write_text(text)
        self.assertEqual(self.generate()["locks"][0]["theorem"], "«上限»")
        cases = spec.generate_premise_mutants(text)
        self.assertEqual(len(cases), 1)
        self.assertEqual(cases[0]["mutated_source"], text.replace("(h : n ≤ 9)", ""))
        self.assertEqual(spec.generate_premise_mutants(text, set()), [])

    def test_unusable_baseline_and_execution_errors_never_kill_mutants(self):
        result = spec.run_spec_premise_mutation(self.root, check_fn=lambda *_: False)
        self.assertEqual((result["status"], result["killed"]), ("FAIL", 0))
        for problem in (
            FileNotFoundError("lake"),
            subprocess.TimeoutExpired("lake", 1),
            subprocess.CompletedProcess([], 1, "", "build failed"),
        ):
            with patch.object(
                spec.subprocess,
                "run",
                side_effect=[subprocess.CompletedProcess([], 0, "", ""), problem],
            ):
                r = spec.run_spec_premise_mutation(self.root)
                self.assertEqual((r["status"], r["killed"]), ("FAIL", 0))

    @patch.object(spec.subprocess, "run")
    def test_completed_scan_requires_matching_module_counts(self, run):
        valid = "ENV_JUNK_MODULE:3:2:Study\n"
        done = "ENV_JUNK_SCAN_DONE\n"
        for output in (
            "",
            done,
            valid,
            valid + done + done,
            "ENV_JUNK_MODULE:0:0:Study\n" + done,
            valid + valid + done,
            done + valid,
            "ENV_JUNK_MODULE:4:0:Study\n" + done,
            "ENV_JUNK_MODULE:1:2:Study\n" + done,
            "ENV_JUNK_MODULE:4:2:Other\n" + done,
            valid + "ENV_VACUOUS:broken\n" + done,
        ):
            run.return_value = subprocess.CompletedProcess([], 0, output, "")
            r = spec.run_env_junk_scan(self.root, [])
            self.assertEqual(r["status"], "FAIL", r)
        run.return_value = subprocess.CompletedProcess([], 0, valid + done, "")
        self.assertEqual(
            spec.run_env_junk_scan(self.root, ["Study", "Study"])["theorems_checked"], 2
        )
        self.assertEqual(
            spec.run_env_junk_scan(self.root, ["Study", "Other"])["status"], "FAIL"
        )
        run.side_effect = subprocess.TimeoutExpired("lake", 1)
        self.assertEqual(spec.run_env_junk_scan(self.root, [])["status"], "FAIL")

    @patch.object(spec.subprocess, "run")
    def test_module_names_cannot_add_lean_commands(self, run):
        for name in ("Study\n#eval 1", "A..B", "A»"):
            self.assertEqual(
                spec.run_env_junk_scan(self.root, [name])["status"], "FAIL"
            )
        run.assert_not_called()

    @unittest.skipUnless(has_toolchain(), "requires the installed Lean 4.36 toolchain")
    def test_real_compiled_imports_and_generated_locks(self):
        (self.root / "lean-toolchain").write_text(TOOLCHAIN + "\n")
        (self.root / "lakefile.toml").write_text(
            'name = "coverage"\ndefaultTargets = ["Study"]\n[[lean_lib]]\nname = "Study"\nroots = ["Study", "DataOnly", "Bad"]\n'
        )
        (self.root / "DataOnly.lean").write_text("def value : Nat := 1\n")
        (self.root / "Bad.lean").write_text(
            "theorem impossible (h : False) : False := h\n"
        )
        subprocess.run(
            ["lake", "build"],
            cwd=self.root,
            capture_output=True,
            text=True,
            timeout=100,
            check=True,
        )
        bad = spec.run_env_junk_scan(self.root, ["Bad", "DataOnly"])
        self.assertEqual(bad["status"], "FAIL", bad)
        self.assertEqual(
            bad["env_vacuous"],
            [{"theorem": "impossible", "detail": "direct_False_binder"}],
        )
        self.assertEqual(bad["modules_without_theorems"], ["DataOnly"])
        study = spec.run_env_junk_scan(self.root, ["Study"])
        self.assertEqual((study["status"], study["theorems_checked"]), ("FAIL", 2), study)
        self.assertEqual([h["binder"] for h in study["env_unused_hypotheses"]], ["_h"])
        (self.root / "Bad.lean").write_text("def corrected : Bool := true\n")
        self.generate()
        audit = self.cli(
            "check_lean_spec_faithfulness.py",
            "--locks",
            str(self.lock),
            "--spec-mutation",
            "--json",
            code=1,
        )
        m = json.loads(audit)["spec_mutation"]
        self.assertEqual(
            {x["theorem"]: x["outcome"] for x in m["mutants"]},
            {"tight": "KILLED", "redundant": "SURVIVED"},
        )
        self.source.write_text(PROOFS.splitlines()[0] + "\n")
        self.generate()
        env = {
            **os.environ,
            "LEAN_SPEC_DIR": str(self.root),
            "LEAN_ENV_SPEC_AUDIT": "1",
            "THEOREM_LOCKS_FILE": str(self.lock),
            "LEAN_SPEC_MUTATION": "1",
            "HYGIENE_ROOT": str(self.root),
        }
        for var in (
            "DIFF_TEST_CMD",
            "GUARD_MUTATION_CATALOG",
            "STATIC_CMD",
            "ABBA_CMD_A",
            "ABBA_CMD_B",
        ):
            env.pop(var, None)
        gate = subprocess.run(
            [str(ROOT / "scripts/check_all_gates.sh")],
            cwd=self.root,
            env=env,
            capture_output=True,
            text=True,
            timeout=150,
            check=False,
        )
        self.assertEqual(gate.returncode, 0, gate.stdout + gate.stderr)
        self.assertIn("ENV CHECK PASS: 1 theorems", gate.stdout)
        self.assertIn("SPEC MUTATION PASS: selected=1, tested=1, killed=1", gate.stdout)
