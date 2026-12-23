import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from test_lean_env_audit import ROOT, TOOLCHAIN, has_toolchain

sys.path.insert(0, str(ROOT / "scripts"))
from change_inventory import impact, inventory
from proof_diagnostics import finding
from proof_routing import classify, process_report
from requirement_data import digest, encoded


class Routing(unittest.TestCase):
    def test_failure_classes_and_response_audit(self):
        def failed(message):
            return finding("Example.lean", 1, 0, message.splitlines())

        bad = failed("unsolved goals\n⊢ 3 < 2")
        branch = failed("unsolved goals\ncase right\nn : Nat\nh : n < 1\nk : n ≥ 1\n⊢ n = 4")
        guard = failed("unsolved goals\nn : Nat\nh : 0 < n\n⊢ n ≠ 0")
        self.assertEqual([classify(x) for x in [bad, branch, guard]],
                         ["counterexample", "decomposition", "missing_premise"])
        self.assertEqual(classify(failed("unsolved goals\nh : False\n⊢ 3 < 2")), "unknown")
        base = dict(type="PROOF_OUTCOME", tools=[2, 3], subgoals=[0, 0], passed=True,
                    assisted=False, retries=0, finding=None)
        records = [dict(base, task="a"),
                   dict(base, task="b", assisted=True, finding=guard, response="retrieve_premises"),
                   dict(base, task="c", passed=False, blocked_by="c", finding=bad, response="bounded_retry")]
        report = process_report(records)
        self.assertEqual(report["warning_count"], 1)
        self.assertEqual(len(report["outcomes"]), 3)
        self.assertEqual(report["scores"], {"tools": 2/3, "subgoals": None, "proof": 2/3})
        with self.assertRaises(ValueError):
            process_report(records * 2)
        cases = json.loads((ROOT / "examples/ci-diagnostics/cases.json").read_text())
        self.assertTrue(all(classify(failed(c["log"])) == "unknown" for c in cases["failures"]))


@unittest.skipUnless(has_toolchain(), "requires Lean 4.36")
class CompiledChanges(unittest.TestCase):
    def test_isolation_and_reverse_closure(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        root = Path(work.name)
        (root / "lean-toolchain").write_text(TOOLCHAIN + "\n")
        (root / "lakefile.toml").write_text('name = "Rules"\n[[lean_lib]]\nname = "Rules"\n')
        src = root / "Rules.lean"
        source = """def Impl.f (n : Nat) := n + 1
def bridge (n : Nat) := Impl.f n
def Spec.f (n : Nat) := Nat.succ n
theorem refinement (n : Nat) : Spec.f n = Impl.f n := by rfl
theorem downstream (n : Nat) : Spec.f n = Impl.f n := refinement n
theorem spare (n : Nat) : n = n := by rfl
"""
        def check(body, expected):
            src.write_text(body)
            cmd = [sys.executable, ROOT / "scripts/check_lean_spec_faithfulness.py", root,
                   "--isolate", "Spec", "Impl", "--json"]
            p = subprocess.run(cmd, capture_output=True, text=True, timeout=120)
            self.assertEqual(p.returncode, expected, p.stdout + p.stderr)
            self.assertEqual(set(json.loads(p.stdout)["spec_impl"]), {"Spec.f"} if expected else set())

        check(source, 0)
        old = impact(inventory(root))
        pin = digest(encoded(old))
        for change in ("Impl.f n", "n + 1", "bridge n"):
            check(source.replace("Nat.succ n", change), 1)
        graph = inventory(root)
        report = impact(graph, old, pin)
        self.assertIn("refinement", report["recheck"])
        self.assertIn("downstream", report["recheck"])
        self.assertIn("spare", report["outside_closure"])
        with self.assertRaises(ValueError):
            impact(graph, old, "0" * 64)
        graph["untracked_inputs"]["generator.py"] = "changed"
        self.assertEqual(impact(graph, old, pin)["outside_closure"], [])

    def test_worker_does_not_reuse_elaborated_commands(self):
        from lean_worker_pool import batch

        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / "lean-toolchain").write_text(TOOLCHAIN + "\n")
            (root / "lakefile.toml").write_text('name = "Warm"\n')
            one = "import Std\ndef previous : Nat := 1\n"
            missing = "import Std\nexample : Nat := previous\n"
            more = "import Lean\nexample : Nat := 0\n"
            report = batch(root, [one, missing, more, one])
            self.assertEqual(report["passed"], [True, False, True, True])
            self.assertEqual(report["header_hits"], 2)
            report = batch(root, [one, missing, missing, one], 2)
            self.assertEqual(report["passed"], [True, False, False, True])
            with self.assertRaises(ValueError):
                batch(root, ["import NonexistentModule123\n"])
