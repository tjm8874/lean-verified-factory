"""Test the protocol with scripted inputs only. No human performance is being measured."""

import copy
import importlib.util
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
DEMO = ROOT / "examples/requirement-review"
sys.path.insert(0, str(ROOT / "scripts"))
import check_requirement_review as cli
import requirement_review as protocol
import requirement_review_report as scoring
from requirement_data import digest, encoded, read_json

module = importlib.util.spec_from_file_location("review_demo", DEMO / "demo.py")
demo = importlib.util.module_from_spec(module)
module.loader.exec_module(demo)


def sample():
    return read_json(DEMO / "study.json")


def synthetic_matrix():
    """Probe the shape and numerical cutoffs only. Never register this generated matrix."""
    study = sample()
    case = study["cases"][0]
    study.update(mode="heldout", cases=[])
    for domain in protocol.DOMAINS:
        for label in protocol.LABELS:
            for _ in range(10):
                i = len(study["cases"]) + 1
                study["cases"].append(
                    dict(
                        case,
                        id=f"C{i:03d}",
                        domain=domain,
                        author="dummy-" + domain,
                        family="test-group",
                        gold=label,
                        requirement=f"TEST ONLY {i}",
                    )
                )
    return study


def labels(study):
    return {r["id"]: r["gold"] for r in study["cases"]}


class ProtocolTests(unittest.TestCase):
    def test_only_selected_material_goes_to_each_reader(self):
        study = sample()
        protocol.validate(study)
        cases = protocol.handles(study)
        self.assertEqual(cases, protocol.handles(json.loads(encoded(study))))
        one = protocol.reading_packet(cases)
        self.assertEqual(set(one), {"schema", "items"})
        self.assertEqual(
            set(one["items"].values()), {c["lean"] for c in cases.values()}
        )
        two = protocol.judgment_packet(
            cases, {key: "EXPLANATION" for key in cases}, "0" * 64
        )
        for case in cases.values():
            self.assertNotIn(case["requirement"].encode(), encoded(one))
            self.assertNotIn(case["lean"].splitlines()[0].encode(), encoded(two))
            for field in ("gold", "id", "author", "family", "source_sha256", "unit"):
                for data in (one, two):
                    self.assertNotIn(case[field].encode(), encoded(data))
        for word in (
            "-- answer",
            "/- comment -/",
            "#eval 4",
            "example : True := by trivial",
            '"revealing text"',
        ):
            bad = sample()
            bad["cases"][0]["lean"] += "\n" + word
            with self.assertRaises(ValueError):
                protocol.validate(bad)

    def test_prespecified_study_and_order(self):
        obj = synthetic_matrix()
        protocol.validate(obj)
        for field, value in (
            ("gold", "weaker"),
            ("author", "reader"),
            ("author", "dummy-LeanRein"),
            ("author", "sample-author"),
            ("family", "sample-retry"),
            ("id", "C002"),
            ("gold", "mixed"),
        ):
            invalid = copy.deepcopy(obj)
            invalid["cases"][0][field] = value
            with self.assertRaises(ValueError):
                protocol.validate(invalid)
        for change in (
            {"judge": "reader"},
            {"cases": obj["cases"][1:]},
            {"salt": "short"},
        ):
            with self.assertRaises(ValueError):
                protocol.validate(dict(obj, **change))
        changed = sample()
        changed["cases"][0]["gold"] = "unrelated"
        self.assertTrue(
            protocol.handles(sample()).keys().isdisjoint(protocol.handles(changed))
        )

    def test_accuracy_pending_floor_and_class_thresholds(self):
        study = synthetic_matrix()
        votes = labels(study)

        def summary():
            return scoring.score(study, votes)["summary"]

        for i in range(0, 40, 10):
            for n in range(1, 5):
                votes[f"C{i + n:03d}"] = "pending"
        boundary = summary()
        self.assertEqual(
            (boundary["total"], boundary["correct"], boundary["pending"]), (80, 64, 16)
        )
        self.assertTrue(boundary["report_only"])
        self.assertTrue(boundary["threshold_met"])
        votes["C005"] = "pending"
        self.assertFalse(summary()["threshold_met"])
        for i in (15, 25):
            votes = labels(study)
            for n in range(i - 4, i + 1):
                votes[f"C{n:03d}"] = "equal"
            self.assertEqual(summary()["correct"], 75)
            self.assertFalse(summary()["threshold_met"])
        votes.pop("C080")
        with self.assertRaises(ValueError):
            summary()
        self.assertIsNone(
            scoring.score(sample(), labels(sample()))["summary"]["threshold_met"]
        )

    def test_changes_machine_abstention_and_wrong_revision(self):
        study = sample()
        first = study["cases"][0]
        first["comparison"] = {
            "glossary_sha256": "a" * 64,
            "allow_result": "true",
            "bounds": None,
        }
        votes = labels(study)
        before = scoring.score(study, votes)
        votes["C001"] = "stronger"
        row = {
            "id": "R01",
            "classification": "weaker",
            "bounds": None,
            "directions": {"added": "proved_present", "removed": "proved_absent"},
            "proofs": {
                "added": "formal_delta_R01_found_added",
                "removed": "formal_delta_R01_no_removed",
            },
        }
        trace = {
            "candidate": {
                "source_sha256": first["source_sha256"],
                "glossary_sha256": "a" * 64,
            },
            "basis": {"rules": {"R01": {"U01": "predicate"}}},
        }
        first["basis_sha256"] = trace["basis_sha256"] = digest(encoded(trace["basis"]))
        delta = {
            "allow_result": "true",
            "schema": "factory.delta.v1",
            "trace": trace,
            "formal_delta": [row],
            "previous_delta": None,
            "proof_sha256": "d" * 64,
            "proof_axioms": {v: [] for v in row["proofs"].values()},
        }
        machine = {"schema": "factory.machine.v1", "results": {"C001": delta}}

        def run():
            return scoring.score(study, votes, machine, before)["summary"]

        summary = run()
        self.assertEqual(summary["machine_disagreements"], 1)
        self.assertEqual(summary["review_change"], {"changed": 1, "unchanged": 2})
        self.assertEqual(summary["false_alarms_on_equal"], 1)
        self.assertEqual(summary["machine"]["not_checked"], 2)
        for rules in (
            {"R01": {"U01": "predicate", "U03": "predicate", "U02": "caller"}},
            {"R01": {"U01": "predicate"}, "R02": {"U01": "predicate"}},
        ):
            trace["basis"]["rules"] = rules
            first["basis_sha256"] = trace["basis_sha256"] = digest(
                encoded(trace["basis"])
            )
            report = scoring.score(study, votes, machine, before)
            case = report["cases"]["C001"]
            self.assertEqual(
                (case["machine_scope"], case["formal_delta"]), ("rule_only", "weaker")
            )
            self.assertIsNone(case["machine_agrees"])
            for k in ("machine_disagreements", "machine_comparable"):
                self.assertEqual(report["summary"][k], 0)
            self.assertEqual(report["summary"]["machine"]["rule_only"], 1)
        trace["basis"]["rules"] = {"R01": {"U01": "predicate"}}
        first["basis_sha256"] = trace["basis_sha256"] = digest(encoded(trace["basis"]))
        trace["basis"]["rules"]["R01"]["U01"] = "caller"
        with self.assertRaises(ValueError):
            run()
        first["basis_sha256"] = trace["basis_sha256"] = digest(encoded(trace["basis"]))
        self.assertEqual(run()["machine"]["caller_pending"], 1)
        trace["basis"]["rules"]["R01"]["U01"] = "predicate"
        first["basis_sha256"] = trace["basis_sha256"] = digest(encoded(trace["basis"]))
        row["bounds"] = {"retried": [0, 1]}
        with self.assertRaises(ValueError):
            run()
        row["bounds"] = None
        delta["allow_result"] = "false"
        with self.assertRaises(ValueError):
            run()
        delta["allow_result"] = "true"
        votes["C001"] = "unrelated"
        self.assertEqual(run()["machine_comparable"], 0)
        row["classification"] = "mixed"
        with self.assertRaises(ValueError):
            run()
        row["classification"] = "weaker"
        trace["candidate"]["source_sha256"] = "c" * 64
        with self.assertRaises(ValueError):
            run()


@unittest.skipUnless(shutil.which("ssh-keygen"), "requires OpenSSH signing")
class SignedReviewTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.work = w = Path(folder.name)
        self.summary = demo.demo(w)
        self.study = DEMO / "study.json"
        self.base = [
            "--study",
            self.study,
            "--study-sha256",
            digest(self.study.read_bytes()),
        ]
        self.read = [
            "--reading",
            w / "lean.answer",
            "--reading-signature",
            w / "lean.answer.sig",
            "--readers",
            w / "reader.allowed",
        ]
        self.judged = [
            "--judgment",
            w / "comparison.answer",
            "--judgment-signature",
            w / "comparison.answer.sig",
            "--judges",
            w / "judge.allowed",
        ]

    def reject(self, *args):
        out = self.work / "rejected.json"
        cmd = ["score", *self.base, *self.read, *(args or self.judged), "--out", out]
        decoded = cli.parser().parse_args(list(map(str, cmd)))
        with (
            patch.object(
                cli,
                "optional",
                side_effect=AssertionError("machine results opened too early"),
            ),
            self.assertRaises(ValueError),
        ):
            cli.execute(decoded)
        result = subprocess.run(
            [sys.executable, demo.CLI, *cmd],
            capture_output=True,
            timeout=15,
            check=False,
        )
        self.assertEqual(result.returncode, 1)
        self.assertFalse(out.exists())
        self.assertEqual(
            json.loads(result.stderr)["error"], "invalid_or_untrusted_review"
        )
        self.assertNotIn(
            sample()["cases"][0]["requirement"].encode(), result.stdout + result.stderr
        )

    def test_attach_pinned_theorem_review_after_signatures(self):
        spec = {"target": "Ledger.same", "nodes": {"Ledger.same": "example"}}
        pin = digest(encoded(spec))
        review = {
            "schema_version": "theorem_review.v1",
            "build": "pass",
            "max_cost_percent": 150,
            "locks": {"same": {
                "spec": spec, "fingerprint": pin, "questions": {"fingerprint": pin},
                "proof_tokens": 3, "elab_heartbeats": 1234,
            }},
        }
        path = self.work / "locks.json"
        path.write_bytes(encoded(review))
        cmd = [
            "score", *self.base, *self.read, *self.judged,
            "--theorem-review", path, "--theorem-review-sha256", digest(path.read_bytes()),
            "--out", self.work / "result.json",
        ]
        args = cli.parser().parse_args(list(map(str, cmd)))
        self.assertEqual(cli.execute(args)["evidence"]["fingerprints"], {"same": pin})
        path.write_bytes(encoded(review) + b" ")
        with self.assertRaises(ValueError):
            cli.execute(args)

    def test_signatures_privacy_and_late_change(self):
        self.assertEqual(self.summary["pending"], 1)
        self.assertEqual(self.summary["correct"], 2)
        self.assertIsNone(self.summary["threshold_met"])
        for name in ("lean.json", "comparison.json", "private.json"):
            self.assertEqual((self.work / name).stat().st_mode & 0o077, 0)
        for case in sample()["cases"]:
            for field in ("requirement", "lean", "author", "id", "unit", "family"):
                self.assertNotIn(case[field].encode(), encoded(self.summary))
        bad = self.work / "changed.json"
        data = sample()
        data["cases"][0]["gold"] = "weaker"
        bad.write_bytes(encoded(data))
        self.base[1] = bad
        self.reject()
        self.base[-1] = digest(bad.read_bytes())
        self.reject()

    def test_incomplete_invalid_or_reused_response(self):
        w = self.work
        original = read_json(w / "comparison.answer")["answers"]
        for i in range(4):
            changes = copy.deepcopy(original)
            pending = next(k for k, v in changes.items() if v["label"] == "pending")
            role = "judgment"
            if i == 0:
                del changes[pending]
            if i == 1:
                changes[pending]["label"] = "stronger"
            if i == 2:
                role = "reading"
            packet = w / f"new{i}.json"
            packet.write_bytes((w / "comparison.json").read_bytes())
            args = demo.submit(packet, role, w / "judge", changes)
            args[0], args[2] = "--judgment", "--judgment-signature"
            if i == 3:
                args[1].write_bytes(args[1].read_bytes() + b"\n")
            self.reject(*args)
        (w / "lean.answer").write_bytes(b"{}")
        self.reject()

    def test_same_key_using_different_principals(self):
        w = self.work
        (w / "judge.allowed").write_text("judge " + (w / "reader.pub").read_text())
        response = w / "comparison.answer"
        replay = w / "reused.answer"
        replay.write_bytes(response.read_bytes())
        demo.run(
            "ssh-keygen",
            "-Y",
            "sign",
            "-n",
            "factory.judgment",
            "-f",
            w / "reader",
            replay,
        )
        self.judged[1] = replay
        self.judged[3] = w / "reused.answer.sig"
        self.reject()
