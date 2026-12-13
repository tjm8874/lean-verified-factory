"""Regression tests for the distinction between examples, witnesses and inclusion."""

import copy
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
sys.path.insert(
    0, str(Path(__file__).resolve().parents[1] / "skills/grill-human/scripts")
)
import delta_domain as domain
import delta_proof as proof
from requirement_data import encoded
from requirement_review_report import attribution, comparison
from test_lean_design import (
    EXAMPLE,
    alternate,
    cli,
    demo,
    grill,
    have_lean,
    interview,
    numeric,
    rt,
)
from test_requirement_trace import DEMO, fixture, read_json, trace


def rule(plan):
    lex, graphs, _ = interview.review(plan)
    return lex["rules"][0], graphs["canRetry"]


def demo_basis():
    plan, inv = demo(), fixture()
    inv["files"]["Design.lean"]["sha256"] = interview.digest(
        (EXAMPLE / "Design.lean").read_bytes()
    )
    record = trace.evidence(plan, read_json(DEMO / "units.json"), inv)
    return trace.reference_basis(record, plan, "e" * 64)


def job(left, right, allow="true", bounds=None, cap=1024, pair="formal_delta"):
    return pair, domain.search(left, right, allow, bounds, cap), left, right


class DomainTests(unittest.TestCase):
    def setUp(self):
        self.a = rule(demo())
        self.b = rule(alternate())

    def test_direction_and_inconclusive(self):
        pair, row, *_ = job(self.a, self.b)
        self.assertEqual(
            row["observations"],
            {
                "added": {
                    "inputs": {"retried": 3, "temporary": True},
                    "reference": "false",
                    "candidate": "true",
                }
            },
        )
        proof.classify(pair, row, {})
        self.assertEqual(row["classification"], "inconclusive")
        proof.classify(pair, row, {"formal_delta_R01_found_added": []})
        self.assertEqual(row["classification"], "changed_unresolved")
        for old, new, allow in ((self.b, self.a, "true"), (self.a, self.b, "false")):
            self.assertEqual(set(job(old, new, allow)[1]["observations"]), {"removed"})

    def test_finite_or_unbounded(self):
        for bound, n in (([0, 2], 6), ({"one_of": [0, 2]}, 4)):
            row = job(self.a, self.b, bounds={"retried": bound})[1]
            self.assertEqual(row["domain_size"], n)
            self.assertTrue(row["exhaustive_search"])
            self.assertFalse(row["observations"])
            self.assertEqual(row["outside_bounds"], "not_checked")
        for bound in (None, {"retried": [0, 10**14]}):
            row = job(self.a, self.b, bounds=bound, cap=1)[1]
            self.assertEqual(row["tested"], 1)
            self.assertFalse(row["exhaustive_search"])
            self.assertFalse(row["observations"])

    def test_mismatched_contract_or_bad_domain(self):
        for key, value in (
            ("unit", "件"),
            ("meaning", "初回を含む回数"),
            ("name", "resends"),
        ):
            bad = copy.deepcopy(self.a)
            bad[0]["inputs"][0][key] = value
            self.assertEqual(job(self.a, bad)[1]["classification"], "incompatible")
        self.assertEqual(job(self.a, self.a, allow="1")[1]["reason"], "allow_result")
        for item in (
            [],
            None,
            [True, 1],
            [-1, 1],
            [2, 1],
            {"one_of": []},
            {"one_of": [3, 3]},
        ):
            with self.assertRaises(ValueError):
                domain.axis(item)
        for item in (
            {},
            {"R01": {}},
            {"R01": {"retried": [0, 1], "temporary": [0, 1]}},
        ):
            with self.assertRaises(ValueError):
                domain.validate(item, {"R01": self.a})

    def test_pinned_source_glossary_and_units(self):
        bundle = tuple(read_json(EXAMPLE / f) for f in ("glossary.json", "trace.json"))
        ref = demo_basis()
        self.assertIs(domain.reference(ref, bundle), ref)
        for key, val in (
            ("rules", {}),
            ("source_sha256", "0" * 64),
            ("glossary_sha256", "1" * 64),
            ("rules", {"R01": {"U02": "caller"}}),
        ):
            with self.assertRaises(ValueError):
                domain.reference(dict(ref, **{key: val}), bundle)
        with self.assertRaises(ValueError):
            trace.reference_basis(
                trace.evidence(demo(), read_json(DEMO / "units.json"), fixture()),
                demo(),
                "e" * 64,
            )

    def test_missing_or_untrusted_proof_and_timeout(self):
        for data in ("", 'AX t ["sorryAx"]', "AX t []\nAX t []", "AX wrong []"):
            with (
                patch.object(proof, "lean", return_value=data),
                self.assertRaises(ValueError),
            ):
                proof.check_program(b"", {"t"})
        jobs = [job(self.a, self.b)]
        with patch.object(
            proof, "lean", side_effect=subprocess.TimeoutExpired("lean", 90)
        ):
            self.assertEqual(proof.prove(jobs, "true"), (None, {}, "timeout"))
        with patch.object(
            proof,
            "lean",
            side_effect=[
                ValueError("Lean failed"),
                "AX formal_delta_R01_found_added []",
            ],
        ):
            source, verified, issue = proof.prove(jobs, "true")
        self.assertNotIn(b"no_removed", source)
        self.assertEqual(issue, "inclusion_unproved")
        self.assertEqual(len(verified), 1)

    def test_mismatched_reference_and_history(self):
        bundle = tuple(read_json(EXAMPLE / f) for f in ("glossary.json", "trace.json"))
        with (
            tempfile.TemporaryDirectory() as d,
            patch.object(grill, "check_dir", return_value=bundle),
        ):
            root = Path(d)
            pin = root / "basis"
            pin.write_bytes(interview.encode(demo_basis()))
            args = (
                "diff",
                EXAMPLE,
                EXAMPLE,
                "--allow-result",
                "true",
                "--out",
                root / "delta",
            )
            for flags in (
                ("--basis", pin),
                ("--basis", pin, "--basis-sha256", "0" * 64),
                ("--previous", EXAMPLE),
                ("--max-cases", 0),
                ("--allow-result", "bad string"),
            ):
                self.assertEqual(cli(*args, *flags)[0], 2)
            self.assertFalse((root / "delta").exists())


@unittest.skipUnless(have_lean(), "Lean 4.36 integration")
class ProofTests(unittest.TestCase):
    def test_compiled_permission_relations_and_scope(self):
        a, b = rule(demo()), rule(alternate())
        mixed = (a[0], [(("lt", ("var", "retried"), ("nat", 2)), "true", "false")])
        same = (
            a[0],
            [
                (("var", "temporary"), 2, "false"),
                (("le", ("var", "retried"), ("nat", 2)), "true", "false"),
            ],
        )
        jobs = [
            job(a, b, pair="weak"),
            job(b, a, pair="strong"),
            job(a, mixed, pair="both"),
            job(a, same, pair="same"),
            job(a, b, pair="finite", bounds={"retried": [0, 2]}),
            job(a, b, pair="enum", bounds={"retried": {"one_of": [0, 2, 5]}}),
        ]
        source, verified, issue = proof.prove(jobs, "true")
        self.assertIsNone(issue)
        self.assertEqual(len(verified), 12)
        self.assertNotIn(b"native_decide", source)
        for (pair, row, *_), expected in zip(
            jobs,
            ["weaker", "stronger", "mixed", "equal", "equal", "equal"],
            strict=True,
        ):
            proof.classify(pair, row, verified)
            self.assertEqual(row["classification"], expected)
        self.assertEqual(proof.prove([job(a, b, cap=1)], "true")[1], {})

    def test_enumerated_result_codes(self):
        def code(word, values):
            plan = demo()
            plan["rules"] = [numeric("R03", word, values)]
            lex, graphs, _ = interview.review(plan)
            return lex["rules"][0], graphs["limitR03"]

        a = code("未満", [2, 0, 0])
        b = code("以下", [2, 2, 0])
        task = job(a, b, allow="2", bounds={"qty": {"one_of": [1, 2, 3]}})
        _, verified, issue = proof.prove([task], "2")
        self.assertIsNone(issue)
        proof.classify(task[0], task[1], verified)
        self.assertEqual(task[1]["classification"], "weaker")

    def test_diff_cli_fixed_candidate_and_previous(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            a, b = EXAMPLE, root / "changed"
            lex, graphs, _ = interview.review(alternate())
            files, _, _ = grill.make_bundle(rt.compile_lean(lex, graphs), lex, graphs)
            grill.publish(b, files)
            ref = root / "basis"
            ref.write_bytes(encoded(demo_basis()))
            out = root / "result"
            # Revert the previous off-by-one while matching the independent basis.
            status, _, err = cli(
                "diff",
                a,
                a,
                "--basis",
                ref,
                "--basis-sha256",
                interview.digest(ref.read_bytes()),
                "--previous",
                b,
                "--allow-result",
                "true",
                "--out",
                out,
            )
            self.assertEqual(status, 0, err)
            self.assertEqual(out.stat().st_mode & 0o077, 0)
            obj = json.loads((out / "Delta.json").read_bytes())
            self.assertEqual(obj["formal_delta"][0]["classification"], "equal")
            self.assertEqual(obj["previous_delta"][0]["classification"], "stronger")
            self.assertEqual(obj["semantic_review"], "not_assessed")
            case = {
                "rule": "R01",
                "unit": "U01",
                "source_sha256": interview.digest((a / "Design.lean").read_bytes()),
                "basis_sha256": interview.digest(ref.read_bytes()),
                "comparison": {
                    "allow_result": "true",
                    "bounds": None,
                    "glossary_sha256": interview.digest(
                        (a / "glossary.json").read_bytes()
                    ),
                },
            }
            self.assertEqual(comparison(case, obj), ("equal", "stronger"))
            self.assertEqual(attribution(case, obj, "equal"), "rule_only")
            self.assertEqual(
                comparison(dict(case, unit="U02"), obj), ("caller_pending", "stronger")
            )
            self.assertEqual(
                obj["caller_evidence"], {"U02": "pending", "U04": "pending"}
            )
            self.assertIn("Delta.md#formal_delta-R01", (out / "guide.md").read_text())
            self.assertEqual(
                obj["proof_sha256"], interview.digest((out / "Delta.lean").read_bytes())
            )
