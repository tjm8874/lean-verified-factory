"""Real Lake errors, locked expression boundaries, #31 references and paired repair outcomes."""

import copy
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = ROOT / "examples/proof-diagnostics"
SCRIPTS = ROOT / "scripts"
sys.path.insert(0, str(SCRIPTS))
from capture_build import receipt, snapshot
from diagnose_proofs import markdown
from proof_boundary import checked_changes, threshold
from proof_diagnostics import byte_offset, diagnose, finding, messages, span
from repair_metrics import analyze, evaluate
from requirement_data import digest, encoded, read_json
from test_lean_design import have_lean

PIN = "3316d718d68c180a7b87c44d77fde8470cf95bcb6990d0174e446b4a5609612a"


class Messages(unittest.TestCase):
    def test_guard_needs_types_named_local_fact_and_single_goal(self):
        lines = ["unsolved goals", "n m : Nat", "valid : n < m", "⊢ n ≤ m"]
        ok = finding("File.lean", 1, 1, lines)
        self.assertEqual(ok["suggestion"], "exact Nat.le_of_lt valid")
        for invalid in (
            lines[2:],
            lines[:2] + lines[3:],
            lines + ["⊢ n > 0"],
            [*lines[:2], "valid : m < n", lines[-1]],
            ["n m : Int", *lines[2:]],
        ):
            item = finding("File.lean", 1, 1, invalid)
            self.assertEqual(item["kind"], "UNCLASSIFIED")
            self.assertIsNone(item["suggestion"])

    def test_leanrein_reversed_nat_order_and_ambiguous_numerals(self):
        for premise, goal, proposal in (
            ("prev ≥ next", "next ≤ prev", "exact le"),
            ("prev > next", "prev ≥ next", "exact Nat.le_of_lt le"),
            ("prev ≥ next", "prev ≤ next", None),
            ("prev ≥ next", "prev > next", None),
            ("3 < 4", "3 ≤ 4", None),
        ):
            lines = [
                "unsolved goals",
                "prev next : Nat",
                "le : " + premise,
                "⊢ " + goal,
            ]
            self.assertEqual(finding("A.lean", 1, 0, lines)["suggestion"], proposal)

    def test_typed_mismatch_needs_both_numeric_types(self):
        data = "\x1b[31merror: My.lean:7:2: Type mismatch\x1b[0m\n  t\nhas type\n  Int\nbut is expected to have type\n  Nat"
        errors = list(
            messages(
                data + "\nwarning: My.lean:8:6: example\nOther.lean:1:2: error: unknown"
            )
        )
        self.assertEqual(len(errors), 2)
        item = finding(*errors[0])
        self.assertEqual((item["actual"], item["expected"]), ("Int", "Nat"))
        for text in (
            "Nat and Int coercion",
            data.replace("  Int\n", "  Bool\n"),
            data[:-3],
        ):
            self.assertEqual(
                finding("My.lean", 7, 2, text.splitlines())["kind"], "UNCLASSIFIED"
            )
        self.assertEqual(byte_offset("あ\nx≤y", 2, 2), 8)
        self.assertIsNone(byte_offset("a", 1, 2))
        self.assertIsNone(byte_offset("a", 0, 0))

    def test_no_fallback_to_larger_region(self):
        d = {
            "edit": {
                "start": 19,
                "end": 200,
                "haves": [{"start": 40, "end": 100}, {"start": 60, "end": 70}],
            }
        }
        self.assertEqual(span(d, 61), {"scope": "have_rhs", "start": 60, "end": 70})
        for offset in (18, 19, 100, 200):
            self.assertIsNone(span(d, offset))
        self.assertIsNone(span({"edit": None}, 50))

    def test_unknown_parse_location_and_build_failure(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "Fail.lean").write_text("bad")
            with patch(
                "proof_diagnostics.parse_theorems", side_effect=ValueError("bad")
            ):
                result = diagnose(root, "error: Fail.lean:1:0: parse failed", 1)
                self.assertIsNone(result["findings"][0]["editable"])
                self.assertEqual(
                    result["findings"][0]["blocked"], "source_not_found_or_unparseable"
                )
                self.assertEqual(
                    diagnose(root, "error: build failed", 1)["findings"][0]["kind"],
                    "UNCLASSIFIED",
                )
                incomplete = diagnose(root, "Build completed", 0)
                self.assertEqual(incomplete["findings"][0]["severity"], "incomplete")
                with self.assertRaises(ValueError):
                    diagnose(root, "error: Fail.lean:1:0: inconsistent", 0)
                escaped = diagnose(root, "error: ../Other.lean:1:1: ```\n# bogus", 1)
                self.assertNotIn("../Other.lean", markdown(escaped))
                self.assertIn("````text", markdown(escaped))

    def test_numeric_boundary_needs_one_step_and_matching_witness(self):
        before = "(n : Nat) : Bool := if n < 3 then true else false"
        for case in ("< 4", "≤ 3", "<= 3"):
            self.assertEqual(
                threshold(before, before.replace("< 3", case), {"n": 3})["variable"],
                "n",
            )
        for after, val in (
            (before, 3),
            (before.replace("3", "5"), 3),
            (before.replace("3", "4"), 2),
            (before.replace("3", "4").replace("true", "false"), 3),
            (before.replace("3", "4"), True),
        ):
            self.assertIsNone(threshold(before, after, {"n": val}))


@unittest.skipUnless(have_lean(), "requires Lean 4.36")
class LakeDiagnosis(unittest.TestCase):
    def setUp(self):
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.work = Path(d.name)
        self.project = self.work / "spec"
        self.project.mkdir()
        (self.project / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n")

    def compile(self, name, text):
        (self.project / (name + ".lean")).write_text(text)
        (self.project / "lakefile.toml").write_text(
            f'name="{name}"\ndefaultTargets=["{name}"]\n[[lean_lib]]\nname="{name}"\n'
        )
        result = subprocess.run(
            ["lake", "build"],
            cwd=self.project,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            timeout=120,
            check=False,
        )
        (self.work / "build.log").write_bytes(result.stdout)
        self.receipt = receipt(snapshot(self.project), result.stdout, result.returncode)
        (self.work / "receipt.json").write_bytes(self.receipt)
        return result.returncode

    def cli(self, code, *extra):
        return subprocess.run(
            [
                sys.executable,
                SCRIPTS / "diagnose_proofs.py",
                "--root",
                self.project,
                "--receipt", self.work / "receipt.json", "--receipt-sha256", digest(self.receipt),
                "--log",
                self.work / "build.log",
                "--exit-code",
                str(code),
                "--out",
                self.work / "reports",
                *extra,
            ],
            capture_output=True,
            check=False,
            timeout=120,
        )

    def test_build_binding(self):
        src = "theorem x (n : Nat) (h : 0 < n) : 0 ≤ n := by skip\n"
        code = self.compile("Trial", src)
        self.assertEqual(code, 1)
        path = self.project / "Trial.lean"
        for body in [src.replace("(h", "(k"), src.replace("skip", "exact Nat.le_of_lt h")]:
            path.write_text(body)
            self.assertEqual(self.cli(code).returncode, 2)
            self.assertFalse((self.work / "reports").exists())
        path.write_text(src)
        self.assertEqual(self.cli(0).returncode, 2)
        (self.work / "build.log").write_bytes(b"other")
        self.assertEqual(self.cli(code).returncode, 2)

    def test_live_build_maps_exact_have_bytes_and_refuses_changed_locks(self):
        tasks = read_json(EXAMPLE / "tasks.json")
        expected = read_json(EXAMPLE / "plan.json")["tasks"][:2]
        source = (
            tasks[0]["source"]
            + "\n"
            + tasks[1]["source"].removeprefix("import Std\n\n")
        )
        code = self.compile("Trial", source)
        self.assertNotEqual(code, 0)
        locked = {
            "locks": [
                {
                    "theorem": name,
                    "file": "Trial.lean",
                    "statement_sha256": t["statement_sha256"],
                }
                for name, t in zip(("widenNext", "spent"), expected, strict=True)
            ]
        }
        lock = self.work / "locks.json"
        lock.write_bytes(encoded(locked))
        result = self.cli(
            code, "--locks", lock, "--locks-sha256", digest(lock.read_bytes())
        )
        self.assertEqual(result.returncode, 1, result.stderr)
        report = read_json(self.work / "reports/report.json")
        self.assertEqual(
            [r["kind"] for r in report["findings"]], [e["kind"] for e in tasks[:2]]
        )
        for row, ref in zip(report["findings"], expected, strict=True):
            edit = row["editable"]
            self.assertEqual(edit["scope"], "have_rhs")
            rhs = source.encode()[edit["start"] : edit["end"]]
            self.assertTrue(rhs.startswith(b"by"))
            self.assertEqual(digest(rhs), ref["span"]["sha256"])
        self.assertEqual((self.project / "Trial.lean").read_text(), source)
        self.assertIn("Nat.le_of_lt h", (self.work / "reports/report.md").read_text())
        locked["locks"][0]["statement_sha256"] = "f" * 64
        mismatch = diagnose(
            self.project, (self.work / "build.log").read_text(), code, locked
        )
        self.assertIsNone(mismatch["findings"][0]["editable"])
        self.assertIsNotNone(mismatch["findings"][1]["editable"])
        self.assertEqual(
            self.cli(code, "--locks", lock, "--locks-sha256", "0" * 64).returncode, 2
        )

    def test_submit_cli_rejects_changed_premise_then_builds_local_repair(self):
        (self.work / "plan.json").write_bytes((EXAMPLE / "plan.json").read_bytes())
        job = self.work / "B/T02"
        job.mkdir(parents=True)
        source = read_json(EXAMPLE / "tasks.json")[1]["source"]
        (job / "Trial.lean").write_text(source)
        (job / "build.log").write_text(
            "error: Trial.lean:4:28: unsolved goals\nused cap : Nat\nh : used < cap\n⊢ used ≤ cap"
        )
        command = [
            sys.executable,
            EXAMPLE / "trial.py",
            "submit",
            self.work,
            PIN,
            "B",
            "T02",
        ]
        for turn, submission in enumerate(
            (
                {"old": "used < cap", "new": "used ≤ cap"},
                {"old": "skip", "new": "exact Nat.le_of_lt h"},
            ),
            1,
        ):
            result = subprocess.run(
                command,
                input=encoded(submission),
                capture_output=True,
                timeout=120,
                check=False,
            )
            self.assertEqual(result.returncode, 0, result.stderr)
            event = read_json(job / f"turn-{turn}.json")
            self.assertEqual(
                (event["turn"], event["passed"], event["arm"]),
                (turn, turn == 2, "control"),
            )
        self.assertEqual((job / "Trial.lean").read_text(), source)
        closed = subprocess.run(
            command,
            input=encoded(submission),
            capture_output=True,
            timeout=120,
            check=False,
        )
        self.assertNotEqual(closed.returncode, 0)
        self.assertFalse((job / "turn-3.json").exists())

    def test_long_proof_is_advice_and_success_is_preserved(self):
        text = (
            "theorem longExample (n : Nat) : n = n := by\n"
            + "  skip\n" * 80
            + "  rfl\n"
        )
        self.assertEqual(self.compile("Trial", text), 0)
        self.assertEqual(self.cli(0).returncode, 0)
        (item,) = read_json(self.work / "reports/report.json")["findings"]
        self.assertEqual(
            (item["kind"], item["severity"]), ("MONOLITHIC_HAVE_SPLIT", "advice")
        )
        self.assertIsNone(item["editable"])

    def test_compiling_boundary_change_refers_to_pinned_lean_witness(self):
        from test_spec_delta import EXAMPLE as retry
        from test_spec_delta import alternate, cli, demo_basis, grill, interview, rt

        basis = self.work / "basis.json"
        basis.write_bytes(encoded(demo_basis()))
        basis_pin = digest(basis.read_bytes())
        after = self.work / "candidate"
        lex, graphs, _ = interview.review(alternate())
        files, _, _ = grill.make_bundle(rt.compile_lean(lex, graphs), lex, graphs)
        grill.publish(after, files)
        directory = self.work / "evidence"
        code, _, err = cli(
            "diff",
            retry,
            after,
            "--basis",
            basis,
            "--basis-sha256",
            basis_pin,
            "--allow-result",
            "true",
            "--out",
            directory,
        )
        self.assertEqual(code, 1, err)
        design = (directory / "Design.lean").read_bytes()
        self.assertEqual(self.compile("Design", design.decode()), 0)
        raw = (directory / "Delta.json").read_bytes()
        pin = digest(raw)
        result = self.cli(
            0, "--basis-sha256", basis_pin, "--delta", directory, "--delta-sha256", pin
        )
        self.assertEqual(result.returncode, 1, result.stderr)
        (item,) = read_json(self.work / "reports/report.json")["findings"]
        self.assertEqual(item["kind"], "BOUNDARY_OFF_BY_ONE")
        self.assertEqual(item["witness"]["inputs"], {"retried": 3, "temporary": True})
        self.assertEqual(item["severity"], "human_review")
        self.assertIsNone(item["editable"])
        candidate = digest(design)
        for args in (
            ("f" * 64, basis_pin, candidate),
            (pin, "f" * 64, candidate),
            (pin, basis_pin, "f" * 64),
        ):
            with self.assertRaises(ValueError):
                checked_changes(directory, *args)
        for mutation in (
            "axioms",
            "unproved",
            "observation",
            "issue",
            "exit",
            "old-only",
        ):
            bad = json.loads(raw)
            row = bad["formal_delta"][0]
            if mutation == "axioms":
                bad["proof_axioms"][row["proofs"]["added"]] = ["sorryAx"]
            elif mutation == "unproved":
                row["directions"]["added"] = "unknown"
            elif mutation == "observation":
                row["observations"]["added"]["inputs"]["retried"] = 2
            elif mutation == "issue":
                bad["proof_issue"] = "timeout"
            elif mutation == "exit":
                bad["exit_code"] = 0
            else:
                bad["formal_delta"] = None
            data = encoded(bad)
            (directory / "Delta.json").write_bytes(data)
            with self.assertRaises(ValueError):
                checked_changes(directory, digest(data), basis_pin, candidate)
        (directory / "Delta.json").write_bytes(raw)
        (directory / "Delta.lean").write_bytes(b"")
        with self.assertRaises(ValueError):
            checked_changes(directory, pin, basis_pin, candidate)


class RepairStudy(unittest.TestCase):
    def setUp(self):
        self.plan = read_json(EXAMPLE / "plan.json")
        self.events = [
            json.loads(line)
            for line in (EXAMPLE / "events.jsonl").read_bytes().splitlines()
        ]

    def test_real_events_and_pinned_sources(self):
        metrics = evaluate(EXAMPLE / "events.jsonl", EXAMPLE / "plan.json", PIN)
        self.assertEqual(metrics["status"], "PASS")
        self.assertEqual(
            self.plan["tasks_sha256"], digest((EXAMPLE / "tasks.json").read_bytes())
        )
        for arm in metrics["arms"].values():
            self.assertEqual(
                (
                    arm["started"],
                    arm["succeeded"],
                    arm["cutoff"],
                    arm["repair_turns"],
                    arm["full_regenerations"],
                ),
                (8, 8, 0, 1.0, 0),
            )
        for task, record in zip(
            read_json(EXAMPLE / "tasks.json"), self.plan["tasks"], strict=True
        ):
            code = task["source"].encode()
            span = record["span"]
            key = task["id"]
            rhs = read_json(EXAMPLE / "candidates.json")[key].encode()
            candidate = code[: span["start"]] + rhs + code[span["end"] :]
            for row in metrics["tasks"][key].values():
                self.assertEqual(
                    row["attempts"][0]["candidate_sha256"], digest(candidate)
                )
        with self.assertRaises(ValueError):
            evaluate(EXAMPLE / "events.jsonl", EXAMPLE / "plan.json", "0" * 64)

    def test_coverage_pairing_and_limits_are_mandatory(self):
        for mutation in (
            self.events[:-1],
            self.events[1:],
            self.events + self.events[:1],
            [self.events[0], *self.events[2:]],
        ):
            with self.assertRaises(ValueError):
                analyze(self.plan, PIN, mutation)
        for key, value in (
            ("turn", 4),
            ("model", "other"),
            ("passed", False),
            ("full_regeneration", 0),
            ("actor", "B"),
            ("plan_sha256", "1" * 64),
        ):
            events = copy.deepcopy(self.events)
            events[1][key] = value
            with self.assertRaises(ValueError):
                analyze(self.plan, PIN, events)

    def test_turn_regression_and_cutoff_cannot_improve_score(self):
        index = next(
            i
            for i, e in enumerate(self.events)
            if e["arm"] == "diagnosed" and e["type"] == "REPAIR_ATTEMPT"
        )
        attempt = self.events[index]
        combined = [
            dict(attempt, turn=1, passed=False, full_regeneration=True),
            dict(attempt, turn=2),
        ]
        events = self.events[:index] + combined + self.events[index + 1 :]
        report = analyze(self.plan, PIN, events)
        self.assertEqual(report["status"], "FAIL")
        self.assertEqual(report["arms"]["diagnosed"]["full_regenerations"], 1)
        events[index + 1]["passed"] = False
        events[index + 2]["type"] = "REPAIR_CUTOFF"
        with self.assertRaises(ValueError):
            analyze(self.plan, PIN, events)
        events.insert(index + 2, dict(attempt, turn=3, passed=False))
        report = analyze(self.plan, PIN, events)
        self.assertEqual(report["status"], "FAIL")
        group = report["arms"]["diagnosed"]
        self.assertEqual(
            (group["succeeded"], group["cutoff"], group["turns"]), (7, 1, 10)
        )


@unittest.skipUnless(have_lean(), "requires Lean 4.36")
class CollectAttempts(unittest.TestCase):
    def test_regrade_both_outcomes_and_stop_on_infrastructure_failure(self):
        import importlib.util
        import os

        spec = importlib.util.spec_from_file_location("trial", EXAMPLE / "trial.py")
        trial = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(trial)
        plan = read_json(EXAMPLE / "plan.json")
        plan["tasks"] = plan["tasks"][:1]
        exercise = read_json(EXAMPLE / "tasks.json")[0]
        task = plan["tasks"][0]
        pin = digest(encoded(plan))
        with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, ELAN_TOOLCHAIN=trial.TOOLCHAIN):
            root = Path(tmp)
            (root / "plan.json").write_bytes(encoded(plan))

            def submit(actor, index, candidate, passed):
                path = root / actor / task["id"]
                path.mkdir(parents=True, exist_ok=True)
                event = dict(actor=actor, task=task["id"], model=plan["model"], turn=index,
                             arm="control" if actor == task["control_actor"] else "diagnosed",
                             type="REPAIR_ATTEMPT", passed=passed, plan_sha256=pin,
                             candidate_sha256=digest(candidate.encode()), full_regeneration=False)
                (path / f"turn-{index}.json").write_bytes(encoded(event))
                (path / f"candidate-{index}.lean").write_text(candidate)

            for candidate, passed in [(exercise["reference"], False), (exercise["source"], True)]:
                submit("A", 1, candidate, passed)
                submit("A", 2, exercise["reference"], True)
                with self.assertRaisesRegex(ValueError, "outcome not reproduced"):
                    trial.collect(root, pin, root / "bad")
                self.assertFalse((root / "bad").exists())
            submit("A", 1, exercise["source"], False)
            for i in range(1, 4):
                submit("B", i, exercise["source"], False)
            trial.collect(root, pin, root / "good")
            rows = [json.loads(s) for s in (root / "good").read_text().splitlines()]
            self.assertEqual([r["passed"] for r in rows if "passed" in r],
                             [False, True, False, False, False])
            self.assertEqual(rows[-1]["type"], "REPAIR_CUTOFF")
            with patch.object(trial, "local_check"), patch.object(
                    subprocess, "run", return_value=subprocess.CompletedProcess([], 1, "")):
                with self.assertRaisesRegex(ValueError, "tool failure"):
                    trial.collect(root, pin, root / "error")
            with patch.object(subprocess, "run", side_effect=FileNotFoundError):
                with self.assertRaisesRegex(ValueError, "parser unavailable"):
                    trial.collect(root, pin, root / "error")
