"""Audit accounting fixtures exercise the evidence reader, not a Lean verifier."""

import copy
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import export_go_audit as export
import measure_audit_loc as audit

GO = b"// Code generated from Rules. DO NOT EDIT.\npackage p\nfunc Guard() {}\nfunc Other() {}\n"
TRIGGER = b"CREATE TRIGGER g AFTER INSERT ON t BEGIN\n SELECT 1;\nEND;\n"
SQL = b"-- BEGIN LEAN-GENERATED SSOT T\n" + TRIGGER + b"-- END LEAN-GENERATED SSOT T\n"
SCHEMA = b"CREATE TABLE t(x);\n" + SQL + b"-- hand written"
IR = "spec/Rules.lean"
GO_PATH = "app/policy_gen.go"
DB = "db/schema.sql"
LOG = b"--- PASS: TestParity (0.1s)\n--- PASS: TestReject (0.2s)\nPASS\n"
ACCEPT = b"con-ron: accepted 1 declarations (--verified)\n"


def encoded(data):
    return json.dumps(data).encode()


def kernel_export(names):
    entries = []
    for theorem in names:
        parent = 0
        for label in theorem.split("."):
            index = len(entries) + 1
            entries.append({"in": index, "str": {"pre": parent, "str": label}})
            parent = index
        entries.append({"thm": {"name": parent, "type": 2, "value": 3}})
    return b"\n".join(map(encoded, entries)) + b"\n"


def put(root, path, data):
    dest = root / path
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_bytes(data)
    return dest


class AuditTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name)
        self.repo = self.base / "repo"
        self.proofs = self.base / "proofs"
        self.manifest = self.proofs / "manifest.json"
        sources = {
            GO_PATH: GO,
            DB: SCHEMA,
            IR: b"def guard := true\n",
            "app/call.go": b"package p\r\n\r\nfunc Call() { Guard() }",
            "app/extra_gen.go": b"// Lean-generated SQLite triggers protect callers.\n",
            "app/generated_lib.rs": b"fn check() {}\n",
            "tests/db.py": b"assert True\n",
            "ci/check.py": b"pass\n",
        }
        for path, data in sources.items():
            put(self.repo, path, data)
        self.evidence = {}
        for path, data in {
            "report.json": encoded({"status": "passed"}),
            "go/regenerated.go": GO,
            "emit.sql": SQL,
            "go/axioms.txt": b"'Factory.checked' does not depend on any axioms\n",
            "go/proof.ndjson": kernel_export(["Factory.checked"]),
            "go/con-ron.log": ACCEPT,
            "store.log": LOG,
        }.items():
            self.blob(path, data)
        self.go = export.target(
            GO_PATH,
            IR,
            "go/regenerated.go",
            [export.unit(audit.lines(GO), "Guard", 3, 3, theorem="Factory.checked")],
            export.proof("go"),
        )
        self.sql = export.target(
            DB,
            IR,
            "emit.sql",
            [
                export.unit(
                    audit.lines(SQL), "g", 2, 4, parity="TestParity", adversarial="TestReject"
                )
            ],
            {
                "suite": {
                    "path": "tests/db.py",
                    "schema_sha256": audit.sha(SCHEMA),
                    "assertions": 1,
                    "status": "passed",
                },
                "three_way_cases": 1,
                "three_way_tests": ["TestParity"],
                "adversarial_tests": ["TestReject"],
                "log": "store.log",
            },
        )
        self.doc = {
            "format": audit.FORMAT,
            "roots": ["app", "db", "spec", "tests", "ci"],
            "report": "report.json",
            "targets": [self.go, self.sql],
            "evidence": self.evidence,
        }
        self.refresh()

    def blob(self, path, data):
        put(self.proofs, path, data)
        self.evidence[path] = audit.sha(data)

    def refresh(self):
        self.doc["inventory_sha256"] = audit.tree_digest(
            audit.inventory(self.repo, self.doc["roots"])
        )

    def seal(self):
        data = encoded(self.doc)
        self.manifest.write_bytes(data)
        return audit.sha(data)

    def count(self, **limits):
        return audit.measure(self.repo, self.manifest, self.seal(), **limits)

    def fails(self, pattern):
        with self.assertRaisesRegex(ValueError, pattern):
            self.count()

    def overrides_fail(self, obj, cases, pattern):
        for key, value in cases:
            with self.subTest(key=key, value=value):
                before = obj[key]
                obj[key] = value
                self.fails(pattern)
                obj[key] = before

    def test_only_scoped_lines_are_separated(self):
        result = self.count()
        self.assertEqual(
            result["totals"],
            {
                "total_loc": 19,
                "human_audit_loc": 15,
                "proved_generated_loc": 1,
                "tested_sql_loc": 3,
                "generated_in_human_loc": 5,
            },
        )
        for path in ("app/extra_gen.go", "app/generated_lib.rs", IR, "tests/db.py", "ci/check.py"):
            self.assertEqual(result["files"][path]["human_audit_loc"], 1)
        self.assertEqual(result["files"]["app/call.go"]["human_audit_loc"], 3)
        trigger = result["files"][DB]["units"][0]
        self.assertEqual((trigger["first"], trigger["last"], trigger["loc"]), (3, 5, 3))
        self.assertEqual(result["files"][DB]["human_audit_loc"], 4)

    def test_unverified_generation_stays_in_both_caps(self):
        self.assertEqual(self.count(max_human=15, max_file=4)["status"], "PASS")
        result = self.count(max_human=14, max_file=3)
        self.assertEqual(result["status"], "FAIL")
        self.assertEqual(result["findings"], [DB + ": 4 human LOC > 3", "total: 15 human LOC > 14"])
        self.go.update(units=[], proof=None)
        self.assertEqual(self.count(max_human=15)["status"], "FAIL")
        self.assertEqual(self.count()["totals"]["generated_in_human_loc"], 6)
        with self.assertRaises(ValueError):
            self.count(max_file=-1)

    def test_independent_pin_required_before_parsing(self):
        digest = self.seal()
        self.doc["targets"] = []
        self.seal()
        with self.assertRaisesRegex(ValueError, "digest mismatch"):
            audit.measure(self.repo, self.manifest, digest)
        data = b'{"format":"a","format":"b"}'
        self.manifest.write_bytes(data)
        with self.assertRaisesRegex(ValueError, "duplicate JSON"):
            audit.measure(self.repo, self.manifest, audit.sha(data))

    def test_missing_and_modified_evidence(self):
        (self.proofs / "store.log").write_bytes(LOG + b"\n")
        self.fails("digest mismatch")
        (self.proofs / "store.log").unlink()
        with self.assertRaisesRegex(ValueError, "missing file"):
            self.count()

    def test_source_drift_even_outside_proved_unit(self):
        for path, raw in [
            (GO_PATH, GO.replace(b"Other", b"Hidden")),
            (GO_PATH, GO.replace(b"\n", b"\r\n")),
            (DB, SCHEMA.replace(b"SELECT 1", b"SELECT 2")),
        ]:
            with self.subTest(path=path):
                dest = self.repo / path
                before = dest.read_bytes()
                dest.write_bytes(raw)
                self.refresh()
                self.fails("regeneration drift")
                dest.write_bytes(before)

    def test_inventory_binds_ir_wiring_tcb_and_new_files(self):
        for path in (IR, "app/call.go", "ci/check.py", "app/new.go", "tests/db.py"):
            with self.subTest(path=path):
                dest = self.repo / path
                before = dest.read_bytes() if dest.exists() else None
                dest.write_bytes(b"changed\n")
                self.fails("inventory changed")
                if before is None:
                    dest.unlink()
                else:
                    dest.write_bytes(before)

    def test_unregistered_markers_do_not_create_an_exemption(self):
        for path, marker in [
            ("app/new.go", GO),
            ("app/new.rs", b"// LEAN-GENERATED SSOT\n"),
            ("app/new.go", b"\xef\xbb\xbf/* Code generated by local */\n"),
            ("app/new.rs", b"// @generated\n"),
            ("db/new.sql", SQL),
            ("db/new.sql", b"  -- end LEAN-GENERATED X\n"),
        ]:
            with self.subTest(path=path):
                dest = put(self.repo, path, marker)
                self.refresh()
                self.fails("unregistered generated marker")
                dest.unlink()

    def test_rejects_aliases_overlap_or_core_exclusions(self):
        self.overrides_fail(
            self.go, [("file", "app/../app/foo.go"), ("file", "missing.go")], "outside inventory"
        )
        self.overrides_fail(
            self.doc,
            [("roots", ["app", "app/call.go"]), ("roots", ["../repo"])],
            "duplicate scope|invalid relative path",
        )
        for path in ["ci/new.go", "spec/new.go", "tests/new.go", "app/unit_test.go"]:
            put(self.repo, path, GO)
            self.go["file"] = path
            self.fails("protected target")
        self.go["file"] = GO_PATH
        self.doc["targets"].append(copy.deepcopy(self.go))
        self.fails("reused emission")
        self.blob("other.go", GO)
        self.doc["targets"][-1]["emitted"] = "other.go"
        self.fails("overlapping emissions")

    def test_links_and_self_comparison(self):
        path = self.proofs / "go/regenerated.go"
        path.unlink()
        path.symlink_to(self.repo / GO_PATH)
        self.fails("symlink")
        path.unlink()
        os.link(self.repo / GO_PATH, path)
        self.fails("compare source to itself")
        (self.repo / "app/alias").symlink_to(self.repo / "db", target_is_directory=True)
        self.fails("linked or internal path")

    def test_false_or_ambiguous_scope(self):
        unit = self.go["units"][0]
        self.overrides_fail(
            unit, [("first", 0), ("last", 5), ("first", True), ("last", 1)], "invalid range"
        )
        self.overrides_fail(unit, [("sha256", "0" * 64)], "digest mismatch")
        self.go["units"].append(dict(unit, name="Other"))
        self.fails("overlapping scopes")
        self.go["units"][1] = export.unit(audit.lines(GO), "Other", 4, 4, theorem=unit["theorem"])
        self.fails("reused theorem")
        self.go["units"][1]["name"] = "Guard"
        self.fails("duplicate scope")

    def test_incomplete_proof_is_not_a_partial_pass(self):
        self.overrides_fail(
            self.go["proof"],
            [
                ("all_inputs", False),
                ("all_inputs", 1),
                ("lean", "skipped"),
                ("con_ron", "--trust"),
                ("extractor", "Anneal"),
                ("deferred", ["binary"]),
            ],
            "incomplete all-input",
        )
        self.blob("report.json", encoded({"status": "failed"}))
        self.fails("report did not pass")

    def test_rechecks_theorem_and_kernel_evidence(self):
        for data in (
            b"",
            ACCEPT + ACCEPT,
            ACCEPT + b"con-ron: rejected\n",
            ACCEPT.replace(b"--verified", b"unchecked"),
        ):
            self.blob("go/con-ron.log", data)
            self.fails("con-ron")
        self.blob("go/con-ron.log", ACCEPT)
        self.blob("go/proof.ndjson", kernel_export(["Factory.checked_more"]))
        self.fails("theorem missing")
        self.blob("go/axioms.txt", b"'Factory.checked' depends on axioms: [unsafe]\n")
        self.fails("unexpected assumptions")

    def test_sql_invalid_boundaries_and_marker_credit(self):
        first, last = SQL.splitlines(keepends=True)[::4]
        for text in (
            TRIGGER + last,
            first + TRIGGER,
            last + TRIGGER + first,
            SQL + SQL,
            first + SQL + last,
        ):
            put(self.repo, DB, text)
            self.fails("SQL markers|SQL region")
        put(self.repo, DB, SCHEMA)
        self.blob("emit.sql", first + SQL + last)
        self.fails("nested SQL markers")
        self.blob("emit.sql", SQL)
        self.sql["units"][0]["first"] = 1
        self.fails("markers cannot be credited")

    def test_distinct_sql_regions_leave_the_gap_human(self):
        sql2 = SQL.replace(b"SSOT T", b"SSOT U").replace(b"TRIGGER g", b"TRIGGER h")
        schema = SCHEMA + b"\n" + sql2
        put(self.repo, DB, schema)
        self.blob("more.sql", sql2)
        self.sql["proof"]["suite"]["schema_sha256"] = audit.sha(schema)
        unit = export.unit(
            audit.lines(sql2), "h", 2, 4, parity="TestParity", adversarial="TestReject"
        )
        self.doc["targets"].append(dict(self.sql, emitted="more.sql", units=[unit]))
        self.refresh()
        row = self.count()["files"][DB]
        self.assertEqual((row["human_audit_loc"], row["tested_sql_loc"]), (6, 6))
        self.assertEqual([u["first"] for u in row["units"]], [3, 9])

    def test_sql_requires_both_kinds_of_test_on_this_schema(self):
        proof = self.sql["proof"]
        self.overrides_fail(
            proof,
            [
                ("three_way_cases", 0),
                ("three_way_tests", []),
                ("adversarial_tests", []),
                ("adversarial_tests", ["TestParity"]),
            ],
            "three-way|missing SQL tests|duplicate SQL test",
        )
        self.overrides_fail(
            proof["suite"],
            [
                ("assertions", 0),
                ("schema_sha256", "0" * 64),
                ("path", "missing"),
                ("status", "skipped"),
            ],
            "adversarial SQL suite",
        )
        self.overrides_fail(
            self.sql["units"][0],
            [("parity", "wrong"), ("adversarial", "wrong")],
            "missing SQL evidence",
        )
        for log in (
            LOG.splitlines()[0],
            LOG + b"    --- SKIP: omitted",
            LOG + b"FAIL\n",
            LOG + LOG,
        ):
            self.blob("store.log", log)
            self.fails("missing or failed SQL")

    def test_rust_must_prove_the_selected_source_without_deferrals(self):
        path = "app/generated_lib.rs"
        raw = (self.repo / path).read_bytes()
        self.blob("emit.rs", raw)
        entry = {
            "schema_version": 3,
            "status": "selected_unit_verified",
            "taint_reasons": [],
            "configuration": {"crate_name": "example"},
            "scope": {"kind": "selected_unit", "roots": ["check"]},
            "selected": [{"path": "example::check"}],
            "deferred": [],
            "assumptions": [],
            "sources": [{"relative_path": path, "sha256": audit.sha(raw)}],
            "audit": {
                "theorem": "Factory.checked",
                "exactType": True,
                "replay": True,
                "kernelsPassed": ["con-ron"],
                "replayedDeclarations": 1,
                "sorryDeclarations": [],
                "axioms": [],
            },
        }
        self.blob("receipt.json", encoded(entry))
        proof = dict(export.proof("go"), extractor="Anneal", receipts={"check": "receipt.json"})
        unit = export.unit(audit.lines(raw), "check", 1, 1, theorem="Factory.checked")
        self.doc["targets"].append(export.target(path, IR, "emit.rs", [unit], proof))
        self.go.update(units=[], proof=None)
        self.assertEqual(self.count()["files"][path]["proved_generated_loc"], 1)
        for override in (
            {"selected": [{"path": "other"}]},
            {"deferred": ["binary"]},
            {"taint_reasons": ["unverified"]},
            {"assumptions": ["profile"]},
            {"sources": []},
            {"audit": dict(entry["audit"], kernelsPassed="con-ron")},
            {"audit": dict(entry["audit"], replayedDeclarations=0)},
        ):
            self.blob("receipt.json", encoded(dict(entry, **override)))
            self.fails("Anneal")
        self.blob("receipt.json", encoded(entry))
        self.blob("report.json", encoded({"status": "passed", "rust_mir": "not_run"}))
        self.fails("Rust replay not run")

    def test_bad_evidence_cli_has_no_credit(self):
        pin = self.seal()
        (self.proofs / "go/axioms.txt").unlink()
        result = subprocess.run(
            [
                sys.executable,
                "-B",
                str(ROOT / "scripts/measure_audit_loc.py"),
                "--manifest",
                str(self.manifest),
                "--trusted-sha256",
                pin,
                "--repo-root",
                str(self.repo),
                "--json",
            ],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(result.returncode, 1, result.stderr)
        output = json.loads(result.stdout)
        self.assertEqual(output["status"], "FAIL")
        self.assertNotIn("totals", output)
        self.assertNotIn("files", output)

    def test_gate_checks_before_in_place_regeneration(self):
        def gates(**options):
            env = dict(
                PATH=os.environ["PATH"],
                HOME=str(self.base),
                PYTHONDONTWRITEBYTECODE="1",
                ALLOW_SKIP_GATE1="1",
                LEAN_SPEC_DIR="unused",
                HYGIENE_ROOT=str(self.repo),
                AUDIT_LOC_MANIFEST=options.pop("AUDIT_LOC_MANIFEST", str(self.manifest)),
                **options,
            )
            r = subprocess.run(
                ["bash", str(ROOT / "scripts/check_all_gates.sh")],
                cwd=self.base,
                env=env,
                text=True,
                capture_output=True,
                check=False,
            )
            return r.returncode, r.stdout + r.stderr

        pin = self.seal()
        code, log = gates(AUDIT_LOC_SHA256=pin, AUDIT_MAX_HUMAN_LOC="15", AUDIT_MAX_FILE_LOC="4")
        self.assertEqual(code, 0, log)
        self.assertIn("Audit LOC: PASS", log)
        for options, expected in [
            ({}, "missing AUDIT_LOC_SHA256"),
            ({"AUDIT_LOC_MANIFEST": "", "AUDIT_LOC_SHA256": ""}, "missing AUDIT_LOC_MANIFEST"),
            ({"AUDIT_LOC_SHA256": pin, "AUDIT_MAX_FILE_LOC": ""}, "invalid int value"),
            ({"AUDIT_LOC_SHA256": pin, "AUDIT_MAX_FILE_LOC": "3"}, "4 human LOC > 3"),
        ]:
            code, log = gates(**options)
            self.assertNotEqual(code, 0)
            self.assertIn(expected, log)
        put(self.repo, GO_PATH, GO + b"\n")
        code, log = gates(AUDIT_LOC_SHA256=pin, SSOT_MANIFEST="absent.toml")
        self.assertNotEqual(code, 0)
        self.assertIn("regeneration drift", log)
        self.assertNotIn("absent.toml", log)
        self.assertEqual((self.repo / GO_PATH).read_bytes(), GO + b"\n")
