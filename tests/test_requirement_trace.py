"""Public, fictional fixtures only. No approval or production signing key is used."""

import copy
import json
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import unittest
from contextlib import closing
from pathlib import Path

from test_lean_env_audit import ROOT, has_toolchain

sys.path.insert(0, str(ROOT / "scripts"))
import check_requirement_trace as trace
import export_requirement_inventory as export
import requirement_ledger as ledger
from requirement_data import digest, encoded, pinned_json, read_json

DEMO = ROOT / "examples/requirement-trace"
PLAN = ROOT / "skills/grill-human/assets/retry.json"
NAME = "FactoryRules.canRetry"
SHA = "a" * 64


def fixture():
    return {
        "schema": "factory.inventory.v1",
        "repository": "test/fixture",
        "root": "rules",
        "commit": "1" * 40,
        "object_format": "sha1",
        "scope_sha256": SHA,
        "exporter_sha256": SHA,
        "toolchain": export.TOOLCHAIN,
        "files": {"Design.lean": {"blob": "1" * 40, "sha256": SHA}},
        "counts": {"Design.lean": {"total": 1, "internal": 0}},
        "declarations": {
            NAME: {
                "file": "Design.lean",
                "kind": "def",
                "lines": [4, 8],
                "source_sha256": SHA,
                "type_sha256": SHA,
            }
        },
    }


class TraceTests(unittest.TestCase):
    def setUp(self):
        self.plan = read_json(PLAN)
        self.links = read_json(DEMO / "units.json")
        self.inv = fixture()
        self.evidence = trace.evidence(self.plan, self.links, self.inv)

    def test_four_units_and_unverified_callers(self):
        report = trace.compare(self.evidence, self.inv, self.inv["commit"])
        self.assertEqual(report["status"], "PASS")
        self.assertEqual(
            report["units"],
            {
                "U01": "linked",
                "U02": "caller_pending",
                "U03": "linked",
                "U04": "caller_pending",
            },
        )
        self.assertEqual(report["semantic_review"], "not_assessed")
        for value in (
            self.plan["request"],
            self.plan["questions"][1]["answer"],
            "FactoryRules",
        ):
            self.assertNotIn(value.encode(), encoded(report))
        self.assertNotIn(self.plan["request"].encode(), encoded(self.evidence))

    def test_gaps_overlaps_bad_utf8_and_bad_examples(self):
        for change in (
            lambda m: m["units"].pop(),
            lambda m: m["units"][2].update(end=32),
            lambda m: m["units"][2].update(end=30),
            lambda m: m["units"][3].update(start=30),
            lambda m: m["units"][2].update(start=True),
            lambda m: m["units"][2].update(id="U01"),
            lambda m: m["units"][0].update(links=[]),
            lambda m: m["units"][0]["links"][0].update(negative=0),
            lambda m: m["units"][0]["links"][0].update(positive=True),
            lambda m: m.update(excluded={NAME: "cannot also exclude a linked rule"}),
        ):
            m = copy.deepcopy(self.links)
            change(m)
            with self.assertRaises(ValueError):
                trace.evidence(self.plan, m, self.inv)
        last = self.links["units"].pop()
        omitted = {k: last[k] for k in ("message", "start", "end")}
        self.links["omissions"] = [{**omitted, "reason": "Separate caller review"}]
        record = trace.evidence(self.plan, self.links, self.inv)
        self.assertEqual(record["omitted_spans"], 1)
        self.assertNotEqual(self.evidence["map_sha256"], record["map_sha256"])

    def test_independent_scope_and_dependencies(self):
        with self.assertRaises(ValueError):
            trace.inventory_check({**self.inv, "repository": "invalid"})
        for key in ("scope_sha256", "exporter_sha256", "toolchain", "repository"):
            candidate = {
                **self.inv,
                key: "test/other" if key == "repository" else "b" * 64,
            }
            self.assertEqual(
                trace.compare(self.evidence, candidate, "1" * 40)["status"], "FAIL"
            )
        candidate = copy.deepcopy(self.inv)
        candidate["files"]["Design.lean"]["sha256"] = "b" * 64
        self.assertEqual(
            trace.compare(self.evidence, candidate, "1" * 40)["units"]["U01"], "recheck"
        )
        with self.assertRaises(ValueError):
            trace.compare(self.evidence, candidate, "2" * 40)
        candidate["declarations"][NAME].update(lines=None, source_sha256=None)
        with self.assertRaises(ValueError):
            trace.evidence(self.plan, self.links, candidate)
        candidate["declarations"]["Other"] = candidate["declarations"].pop(NAME)
        r = trace.compare(self.evidence, candidate, "1" * 40)
        self.assertEqual((r["missing_declarations"], r["new_declarations"]), (1, 1))
        self.assertTrue(all(v == "missing" for v in r["units"].values()))

    @unittest.skipUnless(has_toolchain(), "requires Lean 4.36")
    def test_git_sources_and_real_compiled_surface(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)

            def git(*args):
                return subprocess.check_output(
                    ["git", "-C", repo, *args], text=True
                ).strip()

            git("init", "-q")
            source = repo / "rules/Design.lean"
            source.parent.mkdir()
            scope = {
                "repository": "test/example",
                "root": "rules",
                "modules": ["Design.lean"],
                "excluded": {},
            }

            def commit(body):
                source.write_text(body)
                git("add", "rules")
                git(
                    "-c",
                    "user.name=Test",
                    "-c",
                    "user.email=test@example.invalid",
                    "-c",
                    "commit.gpgsign=false",
                    "commit",
                    "-qm",
                    "case",
                )
                return git("rev-parse", "HEAD")

            code = (ROOT / "examples/lean-design/retry/Design.lean").read_text()
            first = commit(code)
            source.write_text("def dirty : Nat := 0\n")
            base = export.inventory(repo, first, scope)
            self.assertEqual(set(base["declarations"]), {NAME})
            e = trace.evidence(self.plan, self.links, base)
            variants = [
                ("namespace FactoryRules\nend FactoryRules\n", 1, 0, 0),
                (code.replace("canRetry", "mayRetry"), 1, 1, 0),
                (code + "\ndef extra : Bool := true\n", 0, 1, 0),
                (code.replace("< 3", "≤ 3"), 0, 0, 1),
            ]
            for body, missing, new, modified in variants:
                sha = commit(body)
                r = trace.compare(e, export.inventory(repo, sha, scope), sha)
                self.assertEqual(r["status"], "FAIL")
                self.assertEqual(
                    (
                        r["missing_declarations"],
                        r["new_declarations"],
                        r["modified_declarations"],
                    ),
                    (missing, new, modified),
                )
            (source.parent / "Unreviewed.lean").write_text("def extra : Bool := true\n")
            with self.assertRaises(ValueError):
                export.committed_sources(repo, commit(code), scope)


@unittest.skipUnless(shutil.which("ssh-keygen"), "requires OpenSSH signing")
class ServiceTests(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.dir = Path(work.name)
        self.db = self.dir / "test.sqlite3"
        self.inv = fixture()
        self.plan = read_json(PLAN)
        self.links = read_json(DEMO / "units.json")
        self.approvers = self.key("test-reviewer")
        self.auditors = self.key("ledger")

    def key(self, identity):
        key = self.dir / identity
        subprocess.run(
            ["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", key],
            check=True,
            timeout=15,
        )
        allowed = key.with_suffix(".allowed")
        allowed.write_text(identity + " " + key.with_suffix(".pub").read_text())
        return allowed

    def sign(self, record, role, identity):
        return subprocess.run(
            [
                "ssh-keygen",
                "-Y",
                "sign",
                "-n",
                "factory." + role,
                "-f",
                self.dir / identity,
            ],
            input=encoded(record),
            check=True,
            capture_output=True,
            timeout=15,
        ).stdout

    def record(self, previous=None):
        approval = trace.proposal(
            self.plan,
            self.links,
            self.inv,
            "test-reviewer",
            previous[0] if previous else "initial",
        )
        sig = self.sign(approval, "approval", "test-reviewer")
        head = ledger.append(
            self.db,
            approval,
            sig,
            self.approvers,
            initial=previous is None,
            previous=previous,
        )
        proof = self.dir / ("head-" + str(head["count"]) + ".sig")
        proof.write_bytes(self.sign(head, "checkpoint", "ledger"))
        pin = (digest(encoded(head)), proof, self.auditors)
        self.assertEqual(
            ledger.verify(self.db, approval, sig, self.approvers, pin), head
        )
        return approval, sig, pin

    def test_signed_roll_forward_and_rollback(self):
        one, first, prior = self.record()
        backup = self.db.read_bytes()
        two, second, latest = self.record(prior)
        for doc, sig, anchor in (
            (one, first, prior),
            (one, first, latest),
            (two, second, prior),
            (two, second, (latest[0], prior[1], self.auditors)),
            (dict(two, approver="attacker"), second, latest),
        ):
            with self.assertRaises(ValueError):
                ledger.verify(self.db, doc, sig, self.approvers, anchor)
        with self.assertRaises(ValueError):
            ledger.append(self.db, two, second, self.approvers, previous=prior)
        self.db.write_bytes(backup)
        with self.assertRaises(ValueError):
            ledger.verify(self.db, one, first, self.approvers, latest)

    def test_sql_guards_chain_and_separate_signers(self):
        doc, sig, pin = self.record()
        self.assertEqual(self.db.stat().st_mode & 0o777, 0o600)
        self.assertNotIn(self.plan["request"].encode(), self.db.read_bytes())
        with closing(sqlite3.connect(self.db)) as db:
            for sql in (
                "DELETE FROM events",
                "UPDATE events SET seq=3",
                "INSERT OR REPLACE INTO events SELECT * FROM events",
            ):
                with self.assertRaises(sqlite3.IntegrityError):
                    db.execute(sql)
            current, _ = ledger.head(db)
            self.auditors.write_text(
                "ledger " + (self.dir / "test-reviewer.pub").read_text()
            )
            pin[1].write_bytes(self.sign(current, "checkpoint", "test-reviewer"))
            with self.assertRaisesRegex(ValueError, "separate keys"):
                ledger.verify(self.db, doc, sig, self.approvers, pin)
            db.execute("DROP TRIGGER no_edit")
            db.execute("UPDATE events SET event=X'00'")
            db.commit()
            with self.assertRaisesRegex(ValueError, "chain"):
                ledger.verify(self.db, doc, sig, self.approvers, pin)

    def test_private_cli_and_pins(self):
        self.inv["files"]["Design.lean"]["sha256"] = digest(
            (ROOT / "examples/lean-design/retry/Design.lean").read_bytes()
        )
        inv = self.dir / "inventory.json"
        inv.write_bytes(encoded(self.inv))
        with self.assertRaises(ValueError):
            pinned_json(inv, "0" * 64)
        doc = self.dir / "approval.json"
        plan = self.dir / "plan.json"
        plan.write_bytes(PLAN.read_bytes())
        inputs = [
            "--inventory",
            inv,
            "--inventory-sha256",
            digest(inv.read_bytes()),
            "--commit",
            self.inv["commit"],
            "--plan",
            plan,
            "--units",
            DEMO / "units.json",
        ]

        def cli(*args, code=0):
            p = subprocess.run(
                [sys.executable, ROOT / "scripts/check_requirement_trace.py", *args],
                capture_output=True,
                timeout=30,
                check=False,
            )
            self.assertEqual(p.returncode, code, p.stdout + p.stderr)
            self.assertNotIn(self.plan["request"].encode(), p.stdout + p.stderr)
            return p.stdout

        cli(
            "prepare",
            *inputs,
            "--approver",
            "test-reviewer",
            "--previous",
            "initial",
            "--out",
            doc,
        )
        sig = self.dir / "approval.sig"
        sig.write_bytes(self.sign(read_json(doc), "approval", "test-reviewer"))
        auth = [
            "--db",
            self.db,
            "--approval",
            doc,
            "--signature",
            sig,
            "--approvers",
            self.approvers,
        ]
        head = cli("append", *auth, "--initial")
        receipt = self.dir / "receipt.sig"
        receipt.write_bytes(self.sign(json.loads(head), "checkpoint", "ledger"))
        check = [
            "check",
            *auth,
            *inputs,
            "--checkpoint-sha256",
            digest(head),
            "--checkpoint-signature",
            receipt,
            "--auditors",
            self.auditors,
        ]
        self.assertEqual(json.loads(cli(*check))["caller_pending"], 2)
        basis = self.dir / "reference.json"
        result = json.loads(cli(*check, "--export-basis", basis))
        self.assertEqual(result["basis_sha256"], digest(basis.read_bytes()))
        self.assertEqual(read_json(basis)["rules"]["R01"]["U02"], "caller")
        self.assertEqual(basis.stat().st_mode & 0o077, 0)
        self.assertNotIn(self.plan["request"].encode(), basis.read_bytes())
        cli(*check, "--export-basis", basis, code=1)
        plan.write_bytes(encoded(dict(self.plan, request=self.plan["request"] + "!")))
        other = self.dir / "stale.json"
        cli(*check, "--export-basis", other, code=1)
        self.assertFalse(other.exists())
        cli("append", *auth, "--initial", code=1)
