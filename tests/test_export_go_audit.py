"""Fast producer tests use a synthetic report. Live replay instructions are in AUDIT_LOC.md."""

import json
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import check_go_roundtrip as driver
import export_go_audit as exporter
import go_examples as examples
import measure_audit_loc as audit

POLICY = b"""package policy

//lean:ensures result == x + y || result == x - (4294967295 - y) - 1
func Add(x, y uint32) uint32 { return x + y }

//lean:ensures result == (x <= y)
func Fits(x, y uint32) bool { return x <= y }
func Remaining(x, y uint32) uint32 { if x <= y { return y - x }; return 0 }
"""


class ProducerTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name)
        self.report = self.base / "report.json"
        self.stage = self.base / "roundtrip"
        self.manifest = self.base / "roundtrip.audit.json"
        self.src = ROOT / "examples/roundtrip"
        names = examples.SCALAR
        records = [{"in": 1, "str": {"pre": 0, "str": "Factory"}}]
        for index, theorem in enumerate(names, 2):
            records.append({"in": index, "str": {"pre": 1, "str": theorem.split(".")[1]}})
            records.append({"thm": {"name": index, "type": 1, "value": 2}})
        vectors = sorted(examples.matrix(False))
        self.blobs = {
            "Rules.lean": (self.src / "Rules.lean").read_bytes(),
            "Bridge.lean": (self.src / "Bridge.lean").read_bytes(),
            "Emit.lean": (self.src / "Emit.lean").read_bytes(),
            "main.go": (self.src / "main.go.in").read_bytes(),
            examples.POLICY: POLICY,
            "lib.rs": b"// unproved Rust\n",
            examples.MODEL: b"extracted\n",
            "vectors.txt": "".join(f"{k} 0 true 0\n" for k in vectors).encode(),
            "native.txt": b"0 true 0\n" * 81,
            "con-ron.log": b"con-ron: accepted 10 declarations (--verified)\n",
            "proof.ndjson": "\n".join(map(json.dumps, records)).encode(),
            "axioms.txt": "".join(f"'{n}' does not depend on any axioms\n" for n in names).encode(),
        }
        self.negative = {
            "native.txt": b"0 false 0\n" + b"0 true 0\n" * 80,
            "failure.log": b"Bridge.lean:1:1: error: Tactic `rfl` failed: The left-hand side\n  Policy.Fits x y\n",
            examples.MODEL: b"changed\n",
            examples.POLICY: POLICY.replace(b"return x <= y", b"return x < y"),
        }
        self.summary = {
            "native_vectors": 81,
            "axioms": {n: [] for n in names},
            "con_ron_verified_declarations": 10,
            "mutations": {
                "fits": {
                    "symbol": "Fits",
                    "mismatches": 1,
                    "witness": [vectors[0], "0 true 0", "0 false 0"],
                }
            },
        }
        self.doc = {
            "schema": 1,
            "status": "passed",
            "tools": {"go2lean": "v0.5.0", "lean": "Lean (version 4.36.0, test)"},
            "factory": {"sources": driver.factory()["sources"], "dirty": False},
            "rust_mir": "not_run",
            "roundtrip": self.summary,
        }

    def seal(self):
        for folder, data, index in [
            (self.stage, self.blobs, self.summary),
            (self.stage / "fits", self.negative, self.summary["mutations"]["fits"]),
        ]:
            index["sha256"] = {}
            for name, content in data.items():
                path = folder / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(content)
                index["sha256"][name] = audit.sha(content)
        self.report.write_text(json.dumps(self.doc))
        return audit.sha(self.report.read_bytes())

    def test_export_runs_consumer_and_does_not_overwrite(self):
        digest = self.seal()
        result = exporter.export(self.report, digest, "roundtrip")
        self.assertEqual(result["totals"]["proved_generated_loc"], 8)
        self.assertEqual(result["totals"]["generated_in_human_loc"], 1)
        data = audit.load_sealed(self.manifest, result["sha256"])
        self.assertEqual(
            [u["name"] for u in data["targets"][0]["units"]], ["Add", "Fits", "Remaining"]
        )
        self.assertEqual(data["evidence"]["report.json"], digest)
        with self.assertRaises(FileExistsError):
            exporter.export(self.report, digest, "roundtrip")

    def test_untrusted_pin_or_altered_artifact(self):
        digest = self.seal()
        with self.assertRaisesRegex(ValueError, "digest mismatch"):
            exporter.export(self.report, "0" * 64, "roundtrip")
        (self.stage / "fits/native.txt").write_bytes(b"")
        with self.assertRaisesRegex(ValueError, "digest mismatch"):
            exporter.export(self.report, digest, "roundtrip")
        self.assertFalse(self.manifest.exists())

    def test_no_manifest_for_incomplete_verification_even_with_current_hashes(self):
        for obj, key, value, expected in (
            (self.doc, "status", "failed", "successful Factory"),
            (self.doc["factory"], "dirty", True, "successful Factory"),
            (self.doc["factory"], "sources", {}, "successful Factory"),
            (self.doc["tools"], "go2lean", "dev", "successful Factory"),
            (self.summary, "native_vectors", 80, "incomplete example"),
            (self.summary, "con_ron_verified_declarations", 9, "independent replay"),
            (self.blobs, "native.txt", b"", "native replay"),
            (self.blobs, "Bridge.lean", b"theorem t : True := trivial", "unreviewed bridge"),
            (self.blobs, "proof.ndjson", b'{"meta":{}}', "named theorem missing"),
            (self.blobs, examples.MODEL, b"", "Go2Lean model"),
            (self.negative, examples.MODEL, self.blobs[examples.MODEL], "counterexample"),
            (self.negative, "native.txt", self.blobs["native.txt"], "counterexample"),
        ):
            with self.subTest(key=key):
                original = obj[key]
                obj[key] = value
                with self.assertRaisesRegex(ValueError, expected):
                    exporter.export(self.report, self.seal(), "roundtrip")
                self.assertFalse(self.manifest.exists())
                obj[key] = original

    def test_unreviewed_adversarial_suite_is_never_run(self):
        bad = self.stage / exporter.SQL_SUITE
        bad.parent.mkdir(parents=True)
        bad.write_text("raise RuntimeError('must not run')")
        with self.assertRaisesRegex(ValueError, "unreviewed trigger test"):
            exporter.test_triggers(self.stage, b"")

    def test_ssot_rejects_wrong_model_and_missing_negative_control(self):
        original = b"namespace LeanRein.Policy\n"
        blobs = {
            "downstream/spec/LeanRein/Gen/Policy.lean": original,
            exporter.go_leanrein.LIVE: original,
        }
        with self.assertRaisesRegex(ValueError, "unmatched Go2Lean model"):
            exporter.check_ssot({}, blobs)
        blobs[exporter.go_leanrein.LIVE] = original.replace(b"LeanRein", b"Live")
        with self.assertRaisesRegex(ValueError, "missing negative test"):
            exporter.check_ssot(
                {
                    "restored": True,
                    "native_vectors": 1130,
                    "tests": list(exporter.go_ssot.TESTS),
                    "mutations": {},
                },
                blobs,
            )
