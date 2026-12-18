"""Real compiled diagnostic and impact checks (#65)."""

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from test_lean_env_audit import ROOT, TOOLCHAIN, has_toolchain


@unittest.skipUnless(has_toolchain(), "requires Lean 4.36")
class ProofDependencies(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.source = self.root / "Rules.lean"
        (self.root / "lean-toolchain").write_text(TOOLCHAIN + "\n")
        (self.root / "lakefile.toml").write_text('name = "Rules"\n[[lean_lib]]\nname = "Rules"\n')

    def run_cli(self, script, *args, expected=0):
        result = subprocess.run(
            [sys.executable, ROOT / "scripts" / script, self.root, *args],
            capture_output=True, text=True, check=False, timeout=120,
        )
        self.assertEqual(result.returncode, expected, result.stdout + result.stderr)
        return result.stdout

    def audit(self, source, expected):
        self.source.write_text(source)
        subprocess.run(["lake", "build", "Rules"], cwd=self.root, capture_output=True,
                       check=True, timeout=90)
        return self.run_cli("check_lean_spec_faithfulness.py", "--env-check", "--json", expected=expected)

    def test_kernel_usage_and_explosion(self):
        source = """namespace A
theorem keep (P Q : Prop) (p : P) (q : Q) : P ∧ Q := ⟨p, q⟩
theorem both (P : Prop) (a b : P) : P ∧ P := ⟨a, b⟩
theorem nested (P : Prop) (a : P) : Nat → P := fun _ => a
theorem via (P : Prop) (p : P) (np : ¬ P) : True := False.elim (np p)
end A
"""
        report = json.loads(self.audit(source, 0))["env_check"]
        self.assertEqual(report["env_contradiction_discharges"], [
            dict(rule="ENV_CONTRADICTION_DISCHARGE", theorem="A.via", via="False.elim")
        ])
        bad = source.replace("(p : P) (q", "{unused : P ∧ Q} (p : P) (q").replace("⟨a, b⟩", "⟨a, a⟩")
        output = self.audit(bad, 1)
        self.assertEqual(output, self.run_cli("check_lean_spec_faithfulness.py", "--env-check", "--json", expected=1))
        findings = json.loads(output)["env_check"]["env_unused_hypotheses"]
        self.assertEqual(sorted((f["theorem"], f["binder"]) for f in findings),
                         [("A.both", "b"), ("A.keep", "unused")])
        one = bad.replace("theorem keep", "-- allow-unused-hyp: compatibility\ntheorem keep")
        one = one.replace("theorem both", "-- allow-unused-hyp:   \ntheorem both")
        report = json.loads(self.audit(one, 1))["env_check"]
        self.assertEqual(report["allowed_unused_hypotheses"][0]["reason"], "compatibility")
        self.assertEqual([r["binder"] for r in report["env_unused_hypotheses"]], ["b"])

    def test_impact_recomputed_after_proof_only_change(self):
        source = """namespace X
opaque boundary : True := trivial
opaque hidden : True = True := propext Iff.rfl
theorem useHidden : True = True := hidden
def orphan : Prop := True
theorem first : True := boundary
theorem second : True := first
theorem third : True := second
theorem spare : True := trivial
theorem viaAxiom : True = True := propext Iff.rfl
end X
"""
        self.source.write_text(source)
        args = ("check_theorem_locks.py", "--locks", self.root / "locks.json")
        self.run_cli(*args, "--generate")

        def graph():
            return json.loads(self.run_cli(*args, "--proof-deps", "--json"))["proof_graph"]

        before = graph()
        self.assertEqual(before, graph())
        impact = before["assumption_impact"]
        self.assertEqual(impact["X.boundary"], dict(count=3, theorems=["first", "second", "third"]))
        self.assertEqual(impact["X.first"], dict(count=2, theorems=["second", "third"]))
        self.assertEqual(impact["propext"]["theorems"], ["useHidden", "viaAxiom"])
        self.assertTrue({"X.orphan", "X.spare", "X.third"} <= set(before["unexercised_spec_symbols"]))
        third = before["theorems"]["third"]
        self.assertEqual(third["proof_used_opaques"], ["X.boundary"])
        self.assertEqual(third["proof_deps"], ["X.second"])
        self.assertNotIn("X.first", third["spec_deps"])
        self.source.write_text(source.replace(":= first", ":= trivial"))
        after = graph()
        self.assertEqual(after["assumption_impact"]["X.boundary"]["theorems"], ["first"])
        self.assertNotIn("X.first", after["assumption_impact"])
        self.assertIn("X.first", after["unexercised_spec_symbols"])
