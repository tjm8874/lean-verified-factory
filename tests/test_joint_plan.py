"""Compiled proof graphs, negative contracts and integration with the diagnosis/eval tools."""

import copy
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPTS = ROOT / "scripts"
sys.path.insert(0, str(SCRIPTS))

import check_joint_plan as joint
from requirement_data import digest, encoded, read_json


class Joint(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        work = tempfile.TemporaryDirectory()
        cls.addClassCleanup(work.cleanup)
        cls.root = Path(work.name)
        shutil.copytree(
            ROOT / "examples/joint-plan",
            cls.root,
            dirs_exist_ok=True,
            ignore=shutil.ignore_patterns(".lake", "lake-manifest.json"),
        )
        cls.spec = cls.root / "spec"
        cls.plan = read_json(cls.root / "joint_plan.json")
        cls.functions = joint.implementations(cls.root / "impl")
        cls.good = cls.root / "audit.json"
        proc = cls.check(cls.good, cls.root / "joint_plan.json")
        if proc.returncode:
            raise ValueError(proc.stderr)
        cls.report = read_json(cls.good)

    @classmethod
    def check(cls, out, plan):
        return subprocess.run(
            [
                sys.executable,
                SCRIPTS / "check_joint_plan.py",
                cls.spec,
                "--plan",
                plan,
                "--plan-sha256",
                digest(plan.read_bytes()),
                "--out",
                out,
            ],
            check=False,
            capture_output=True,
            text=True,
            timeout=200,
        )

    def test_compiled_duplicate_and_invariant_mutants(self):
        self.assertTrue(self.report["passed"])
        self.assertEqual(self.report["checked"], 4)
        source = self.spec / "Billing.lean"
        clean = source.read_text()
        try:
            # A real proof of the same proposition, now reusing precisely the
            # same direct premise set as reserveValid. Rebuild must succeed.
            source.write_text(
                clean.replace(":= reserveValid (reserve n)", ":= advance (reserve n)")
            )
            path = self.root / "duplicate.json"
            result = self.check(path, self.root / "joint_plan.json")
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertEqual(
                read_json(path)["overlaps"],
                [
                    {
                        "pair": ["Billing.ordered", "Billing.reserveValid"],
                        "jaccard": 1.0,
                        "same_statement": False,
                    }
                ],
            )
        finally:
            source.write_text(clean)
        plan = copy.deepcopy(self.plan)
        del plan["units"][0]["invariants"]
        missing = self.root / "missing.json"
        missing.write_bytes(encoded(plan))
        path = self.root / "bad.json"
        result = self.check(path, missing)
        self.assertEqual(result.returncode, 2)
        self.assertIn("invalid record fields", result.stderr)
        self.assertFalse(path.exists())

    def test_inventory_and_contract_drift(self):
        inv = self.report["inventory"]

        def reject(change):
            plan = copy.deepcopy(self.plan)
            change(plan)
            with self.assertRaises(ValueError):
                joint.audit(plan, inv, self.functions)

        reject(lambda p: p["units"][0].update(definition="Billing.missing"))
        reject(lambda p: p["relations"].clear())
        reject(lambda p: p["relations"][0]["targets"].pop())
        reject(lambda p: p["helpers"].clear())
        reject(lambda p: p["closure_sha256"].pop("Billing.advance"))
        reject(lambda p: p["units"][1].update(invariants=[]))
        reject(lambda p: p["units"][1].update(theorem="Billing.reserveValid"))
        omitted = copy.deepcopy(self.plan)
        omitted["units"][1]["premises"].remove("Billing.advance")
        self.assertIn(
            ["undeclared premise", "Billing.settleValid"],
            joint.audit(omitted, inv, self.functions)["findings"],
        )
        with self.assertRaisesRegex(ValueError, "implementation drift"):
            joint.audit(self.plan, inv, self.functions | {"contract.go:NeverPlanned"})

    def test_compiled_guards_and_triviality(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d)
            spec = path / "spec"
            shutil.copytree(
                self.spec,
                spec,
                ignore=shutil.ignore_patterns(".lake", "lake-manifest.json"),
            )
            with (spec / "Billing.lean").open("a") as file:
                file.write("""
theorem repeatGuard (x : Nat) (h : x > 0) : x > 0 := h
theorem reflexive (n : Nat) (pos : n > 0) : n = n := rfl
""")
            inv = joint.index(spec)
            self.assertTrue(inv["theorems"]["repeatGuard"]["trivial"])
            self.assertTrue(inv["theorems"]["reflexive"]["trivial"])
            match = next(
                c
                for c in inv["theorems"]["repeatGuard"]["candidates"]
                if c["theorem"] == "reflexive"
            )
            self.assertEqual(match["guards"], 1)
            self.assertFalse(match["signature"])
            plan = copy.deepcopy(self.plan)
            for key in ("repeatGuard", "reflexive"):
                plan["helpers"].append(
                    {"theorem": key, "invariants": ["boundary"], "premises": []}
                )
                plan["closure_sha256"][key] = inv["theorems"][key]["closure_sha256"]
            report = joint.audit(plan, inv, self.functions)
            self.assertIn(["trivial theorem", "repeatGuard"], report["findings"])

    def test_supported_adapters_and_fail_closed(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / "a.rs").write_text("pub fn test(n: usize) -> usize { n+1 }")
            (root / "b.cu").write_text("__device__ int bounded(int x) { return x+1; }")
            self.assertEqual(joint.implementations(root), {"a.rs:test", "b.cu:bounded"})
            (root / "a.rs").write_text("impl Hidden { fn test() {} }")
            with self.assertRaises(ValueError):
                joint.implementations(root)

    def test_real_failure_retrieves_other_statements(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d)
            source = path / "Billing.lean"
            source.write_text(
                (self.spec / "Billing.lean")
                .read_text()
                .replace(
                    "Nat.lt_trans (reserveValid n) (ordered n)",
                    "by exact Nat.le_refl n",
                )
            )
            proc = subprocess.run(
                ["lean", "Billing.lean"],
                cwd=path,
                check=False,
                capture_output=True,
                timeout=60,
            )
            self.assertNotEqual(proc.returncode, 0)
            (path / "failure.log").write_bytes(proc.stdout + proc.stderr)
            from capture_build import receipt, snapshot
            data = receipt(snapshot(path), (path / "failure.log").read_bytes(), 1)
            pinfile = path.parent / "build-receipt.json"
            pinfile.write_bytes(data)
            cmd = [
                sys.executable,
                SCRIPTS / "diagnose_proofs.py",
                "--receipt", pinfile, "--receipt-sha256", digest(data),
                "--root",
                path,
                "--log",
                path / "failure.log",
                "--exit-code",
                "1",
                "--joint-report",
                self.good,
                "--joint-report-sha256",
                digest(self.good.read_bytes()),
                "--out",
                path / "out",
            ]
            result = subprocess.run(
                cmd, check=False, capture_output=True, text=True, timeout=60
            )
            self.assertEqual(result.returncode, 1, result.stderr)
            rows = read_json(path / "out/report.json")["findings"]
            candidates = rows[0]["premise_candidates"]
            self.assertEqual(candidates[0]["theorem"], "Billing.ordered")
            self.assertIn("Billing.reserve", candidates[0]["shared"])
            self.assertIn("Billing.advance", [v["theorem"] for v in candidates])
            self.assertFalse(rows[0]["editable"])

    def test_joint_study_synthetic_metrics(self):
        # Test the accounting only. These invented token counts are not an experiment.
        data = ROOT / "examples/proof-diagnostics"
        plan = read_json(data / "plan.json")
        for task in plan["tasks"]:
            task["joint_plan_sha256"] = self.report["plan_sha256"]
        trial = self.root / "paired.json"
        trial.write_bytes(encoded(plan))
        pin = digest(trial.read_bytes())
        events = self.root / "synthetic.jsonl"
        rows = []
        for line in (data / "events.jsonl").read_text().splitlines():
            event = json.loads(line)
            event["plan_sha256"] = pin
            if event["type"] == "REPAIR_ATTEMPT":
                planned = event["arm"] == "diagnosed"
                event.update(
                    tokens=10,
                    edits=2,
                    plan_adherent=True if planned else None,
                    joint_plan_sha256=self.report["plan_sha256"] if planned else None,
                )
            rows.append(event)
        cmd = [
            sys.executable,
            SCRIPTS / "eval_agent_efficiency.py",
            events,
            "--joint-study",
            "--repair-plan",
            trial,
            "--repair-plan-sha256",
            pin,
            "--json",
        ]
        events.write_bytes(b"".join(map(encoded, rows)))
        parsed = json.loads(subprocess.check_output(cmd, timeout=30))
        self.assertEqual(parsed["turns_saved"], 0)
        planned = parsed["arms"]["diagnosed"]
        self.assertEqual(
            (planned["edit_density"], planned["tokens"], planned["plan_adherence"]),
            (2, 80, 1),
        )
        rows[1]["joint_plan_sha256"] = "x"
        events.write_bytes(b"".join(map(encoded, rows)))
        self.assertEqual(
            subprocess.run(
                cmd, check=False, capture_output=True, timeout=30
            ).returncode,
            2,
        )
