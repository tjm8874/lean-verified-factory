"""Trusted compiled closure, source-only legacy locks and independent shadows."""
import os
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_lean_axioms import audit_lean_dir, run_env_axiom_audit
from check_theorem_locks import read_locks, verify_locks
from test_lean_design import have_lean

SOURCE = """namespace X
structure Req where
  live : Bool
def enabled (x : Req) := x.live
abbrev canApprove (x : Req) := enabled x
theorem policy_ok : canApprove ⟨true⟩ = true := by rfl
end X
"""


class KernelOptions(unittest.TestCase):
    def test_bypass(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "Rules.lean"
            for text in ("set_option debug.skipKernelTC true",
                         "set_option /- gap -/\ndebug.skipKernelTC true in"):
                p.write_text(text)
                self.assertEqual(audit_lean_dir(p.parent, set())["status"], "FAIL")
            p.write_text("-- " + text.replace("\n", " "))
            self.assertEqual(audit_lean_dir(p.parent, set())["status"], "PASS")


@unittest.skipUnless(have_lean(), "requires Lean 4.36")
class CompiledLocks(unittest.TestCase):
    def test_closure(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n")
            (root / "lakefile.toml").write_text('name = "Rules"\n[[lean_lib]]\nname = "Rules"\n')
            source = root / "Rules.lean"
            source.write_text(SOURCE)
            path = root / "locks.json"
            subprocess.run([sys.executable, ROOT / "scripts/check_theorem_locks.py",
                            root, "--locks", path, "--generate", "--closure"], check=True)
            locks = read_locks(path)
            source.write_text(SOURCE.replace("by rfl", "by decide"))
            self.assertEqual(verify_locks(root, locks)["status"], "PASS")
            source.write_text(SOURCE.replace(":= x.live", ":= true"))
            self.assertEqual(verify_locks(root, locks)["findings"][0]["rule"], "closure_drift")
            del locks["locks"][0]["closure_sha256"]
            self.assertEqual(verify_locks(root, locks)["status"], "PASS")

    def test_shadow(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n")
            (root / "lakefile.toml").write_text('name = "Shadow"\n[[lean_lib]]\nname = "Shadow"\n')
            source = (ROOT / "examples/spec-delta/Shadow.lean").read_text()
            for bound in (3, 4, 2):
                (root / "Shadow.lean").write_text(source.replace("x < 3", f"x < {bound}"))
                result = subprocess.run(["lake", "build", "Shadow"], cwd=root,
                                        capture_output=True, text=True, timeout=90)
                if bound == 3:
                    self.assertEqual(result.returncode, 0, result.stdout)
                    self.assertEqual(run_env_axiom_audit(root, ["Shadow"])["status"], "PASS")
                else:
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn("error: Shadow.lean:", result.stdout)

    def test_signed_fixture(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            script = ROOT / "examples/continuous-requirements/review_fixture.py"
            for name in ("first", "second"):
                subprocess.run([sys.executable, script, "--out", root / name],
                               check=True, timeout=90, env=dict(os.environ, ELAN_TOOLCHAIN="leanprover/lean4:v4.36.0"))
            for name in ("fixture.json", "fixture.md", "fixture.tsv"):
                self.assertEqual((root / "first" / name).read_bytes(), (root / "second" / name).read_bytes())
            packet = json.loads((root / "first/fixture.json").read_text())
            self.assertEqual(packet["current"], "reconsider")
            self.assertEqual(packet["applied"], 0)
            self.assertEqual(packet["human_approvals"], 0)
