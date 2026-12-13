"""Gate 1 must visit the requested compiled modules, even for a clean stdin script."""

import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import check_lean_axioms as check

TOOLCHAIN = "leanprover/lean4:v4.36.0"


def has_toolchain():
    return (
        shutil.which("lake")
        and shutil.which("elan")
        and TOOLCHAIN
        in subprocess.run(
            ["elan", "toolchain", "list"], check=True, text=True, capture_output=True
        ).stdout.split()
    )


class CompiledAuditTests(unittest.TestCase):
    @patch.object(check.subprocess, "run")
    def test_no_success_on_empty_or_ambiguous_checker_output(self, run):
        for output in (
            "",
            "ENV_AXIOM_AUDIT_FAIL:2\n",
            "ENV_AXIOM_AUDIT_PASS:0\n",
            "ENV_AXIOM_AUDIT_PASS:3\n" * 2,
        ):
            run.return_value = subprocess.CompletedProcess([], 0, output, "")
            res = check.run_env_axiom_audit(ROOT, ["Rules"])
            self.assertEqual(res["status"], "FAIL")
            self.assertEqual(res["findings"][0]["rule"], "env_audit_incomplete")

    @unittest.skipUnless(has_toolchain(), "requires the installed Lean 4.36 toolchain")
    def test_compiled_rules_and_indirect_axiom(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            (root / "lean-toolchain").write_text(TOOLCHAIN + "\n")
            (root / "lakefile.toml").write_text(
                'name = "envtest"\n[[lean_lib]]\nname = "Rules"\n[[lean_lib]]\nname = "Nested"\n'
            )
            shutil.copyfile(ROOT / "examples/roundtrip/Rules.lean", root / "Rules.lean")
            (root / "Nested").mkdir()
            (root / "Nested/Base.lean").write_text("axiom unapproved : False\n")
            (root / "Nested/Proof.lean").write_text(
                "import Nested.Base\ntheorem indirect : False := unapproved\n"
            )
            subprocess.run(
                ["lake", "build", "Rules", "Nested.Proof"],
                check=True,
                capture_output=True,
                text=True,
                cwd=root,
                timeout=120,
            )
            good = check.run_env_axiom_audit(root, ["Rules"])
            self.assertEqual(good["status"], "PASS", good)
            self.assertEqual(good["declarations_checked"], 3)
            # No axiom declaration occurs in the selected file, only in its dependency.
            bad = check.run_env_axiom_audit(root, ["Nested.Proof"])
            self.assertEqual(bad["status"], "FAIL", bad)
            self.assertGreater(bad["declarations_checked"], 0, bad)
            self.assertTrue(
                any(
                    f["rule"] == "env_unapproved_axiom" and "indirect::unapproved" in f["detail"]
                    for f in bad["findings"]
                ),
                bad,
            )
