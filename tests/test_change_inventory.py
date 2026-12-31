import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from test_lean_env_audit import ROOT, TOOLCHAIN, has_toolchain

sys.path.insert(0, str(ROOT / "scripts"))
from change_inventory import constructive_plan, impact, inventory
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
                         ["unverified_numeric", "decomposition", "missing_premise"])
        self.assertEqual(classify(failed("unsolved goals\nh : False\n⊢ 3 < 2")), "unknown")
        base = dict(type="PROOF_OUTCOME", tools=[2, 3], subgoals=[0, 0], passed=True,
                    assisted=False, retries=0, finding=None)
        records = [dict(base, task="a"),
                   dict(base, task="b", assisted=True, finding=guard, response="retrieve_premises"),
                   dict(base, task="c", passed=False, blocked_by="c", finding=bad, response="bounded_retry")]
        report = process_report(records)
        self.assertEqual(report["warning_count"], 1)
        groups = process_report([dict(records[0], model="m", task_kind="constructive_def_thm"),
                                 dict(records[2], model="m", task_kind="declarative_proof",
                                      instruction_violation=True)])["by_model_task_kind"]["m"]
        self.assertEqual(groups["constructive_def_thm"]["success_rate"], 1)
        self.assertIsNone(groups["constructive_def_thm"]["violation_rate"])
        self.assertEqual(groups["declarative_proof"]["violation_rate"], 1)
        self.assertEqual(len(report["outcomes"]), 3)
        self.assertEqual(report["scores"], {"tools": 2/3, "subgoals": None, "proof": 2/3})
        with self.assertRaises(ValueError):
            process_report(records * 2)
        cases = json.loads((ROOT / "examples/ci-diagnostics/cases.json").read_text())
        self.assertTrue(all(classify(failed(c["log"])) == "unknown" for c in cases["failures"]))


@unittest.skipUnless(has_toolchain(), "requires Lean 4.36")
class CompiledChanges(unittest.TestCase):
    def test_construction_pairs(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean-toolchain").write_text(TOOLCHAIN + "\n")
            (root / "lakefile.toml").write_text('name = "Rules"\n[[lean_lib]]\nname = "Rules"\n')
            (root / "Rules.lean").write_text("""
def make (n : Nat) := n+1
def predicate (n : Nat) : Prop := n < n+1
theorem predicate_ok (n : Nat) : predicate n := Nat.lt_succ_self n
theorem bound (n : Nat) : n < make n := Nat.lt_succ_self n
abbrev HasWitness (n : Nat) := ∃ k, k = n
abbrev Later (n : Nat) := ∀ m : Nat, HasWitness (n+m)
theorem late (n : Nat) : Later (make n) := fun _ => ⟨_, rfl⟩
theorem wrapped (n : Nat) : HasWitness (make n) := ⟨_, rfl⟩
theorem bare (n : Nat) : ∃ k, k = make n := ⟨_, rfl⟩
theorem indirect (n : Nat) (_h : n < make n) : n = n := rfl
noncomputable def hide (n : Nat) := n + 1
noncomputable def guess : Nat := Classical.choose (show ∃ n : Nat, n = 1 from ⟨1, rfl⟩)
theorem hidden (n : Nat) : n < hide n := Nat.lt_succ_self n
theorem guessed : guess = 1 := Classical.choose_spec (show ∃ n : Nat, n = 1 from ⟨1, rfl⟩)
""")
            cmd = [sys.executable, ROOT / "scripts/check_lean_spec_faithfulness.py",
                   root, "--json", "--constructive-pair", "make", "bound"]
            good = subprocess.run(cmd, capture_output=True, text=True, timeout=120)
            self.assertEqual(good.returncode, 0, good.stdout + good.stderr)
            for impl, proof in [("make","late"), ("make","bare"), ("make", "wrapped"), ("make","indirect"), ("hide","hidden"),
                                ("guess","guessed"), ("absent","bound"), ("predicate", "predicate_ok")]:
                cmd.extend(["--constructive-pair", impl, proof])
            bad = subprocess.run(cmd, capture_output=True, text=True, timeout=120)
            self.assertEqual(bad.returncode, 1, bad.stdout + bad.stderr)
            failures = json.loads(bad.stdout)["constructive_pairs"]
            self.assertEqual(len(failures), 8, failures)
            self.assertTrue(all(f["rule"] == "NON_CONSTRUCTIVE_ESCAPE" for f in failures))

    def test_generated_equation(self):
        import shutil
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "spec"
            shutil.copytree(ROOT / "examples/constructive-plan", root, ignore=shutil.ignore_patterns(".lake"))
            plan = json.loads((root / "plan.json").read_text())
            source = root / "Allocation.lean"
            source.write_text(source.read_text().replace("Nat.min_eq_left h", "by simp [grant, Nat.min_eq_left h]"))
            graph = inventory(root)
            self.assertIn("Allocation.grant.eq_1", graph["nodes"])
            self.assertEqual(constructive_plan(graph, plan), [])
            source.write_text(source.read_text() + "\ntheorem Allocation.authored.eq_1 : True := trivial\n")
            self.assertEqual([x["theorem"] for x in constructive_plan(inventory(root), plan)], ["Allocation.authored.eq_1"])

    def test_namespace_plan(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean-toolchain").write_text(TOOLCHAIN + "\n")
            (root / "lakefile.toml").write_text('name = "Rules"\n[[lean_lib]]\nname = "Rules"\n')
            (root / "Rules.lean").write_text("""
namespace Build
def make (n : Nat) := n+1
theorem bound (n : Nat) : n < make n := Nat.lt_succ_self n
private theorem internalOnly : True := trivial
theorem Extra.existsOnly (n : Nat) : ∃ k, k = n := ⟨_, rfl⟩
end Build
theorem BuildOther.outside : True := trivial
""")
            pairs = {"Build.bound": "Build.make"}
            plan = dict(namespace="Build", pairs=pairs, allow_declarative={})
            graph = inventory(root)
            failures = constructive_plan(graph, plan)
            self.assertEqual([item["theorem"] for item in failures], ["Build.Extra.existsOnly"])
            self.assertEqual(failures[0]["rule"], "NON_CONSTRUCTIVE_ESCAPE")
            for invalid in ({"Build.bound": "skip"}, {"Build.missing": "obsolete"},
                            {"Build.Extra.existsOnly": " "}, {"BuildOther.outside": "wrong namespace"}):
                with self.assertRaises(ValueError):
                    constructive_plan(graph, dict(plan, allow_declarative=invalid))
            plan["allow_declarative"] = {"Build.Extra.existsOnly": "auxiliary existence lemma"}
            path = root / "plan.json"
            path.write_bytes(encoded(plan))
            cmd = [sys.executable, ROOT / "scripts/check_lean_spec_faithfulness.py", root,
                   "--json", "--constructive-plan", path, "--constructive-plan-sha256",
                   digest(path.read_bytes())]
            good = subprocess.run(cmd, text=True, capture_output=True, timeout=120)
            self.assertEqual(good.returncode, 0, good.stdout + good.stderr)
            self.assertEqual(json.loads(good.stdout)["allow_declarative"], plan["allow_declarative"])
            path.write_bytes(encoded(dict(plan, allow_declarative={})))
            bad = subprocess.run(cmd, text=True, capture_output=True, timeout=120)
            self.assertEqual(bad.returncode, 1)
            self.assertIn("SHA-256 mismatch", bad.stdout)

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

        private = source.replace("def Impl.f", "def Impl.g (n : Nat) := n + 2\nprivate def Impl.f")
        check(private, 0)
        for call in ("Impl.f n", "bridge n"):
            check(private.replace("Nat.succ n", call), 1)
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
