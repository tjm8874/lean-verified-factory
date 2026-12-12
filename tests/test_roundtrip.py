"""Receipt policy tests use synthetic metadata. No fixture certifies a Rust program."""
import copy
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import check_roundtrip as rt


class ReceiptTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.out = Path(tmp.name)
        (self.out / "mir").mkdir()
        for name in ("mir/request.json", "lib.rs", "Spec.lean", "Proof.lean"):
            (self.out / name).write_text(name)
        self.receipt = {
            "schema_version": 3, "status": "selected_unit_verified", "experimental": True,
            "candidate_features": ["mir_ast", "mir_semantics"],
            "observed_anneal_unstable_features": [
                {"id": "capture_alpha", "source": "capture"},
                {"id": "mir_ast", "source": "cartridge"},
                {"id": "mir_semantics", "source": "cartridge"},
            ],
            "elaboration_sandbox": "linux_bwrap", "taint_reasons": [],
            "configuration": {"target": "x86_64-unknown-linux-gnu", "crate_name": "roundtrip",
                              "edition": "2024", "overflow_checks": False},
            "scope": {"kind": "selected_unit", "roots": ["add"]},
            "selected": [{"path": "add"}],
            "request_sha256": rt.sha(self.out / "mir/request.json"),
            "sources": [{"relative_path": "lib.rs", "sha256": rt.sha(self.out / "lib.rs")}],
            "audit": {
                "theorem": "Proof.verify", "specification": "Spec.specs",
                "canonicalRoot": "Trusted.MirSemantics.UnitTheorem",
                "replay": True, "exactType": True, "sorryDeclarations": [],
                "kernelsPassed": ["con-ron"], "replayedDeclarations": 2264,
                "axioms": ["propext"], "sources": [
                    {"module": m, "role": role, "sourceSha256": rt.sha(self.out / (m + ".lean"))}
                    for m, role in (("Proof", "proof"), ("Spec", "specification"))]},
        }

    def test_accepts_matching_scope(self):
        rt.check_receipt(self.receipt, self.out)

    def test_v2_requires_explicit_profile_and_complete_source_list(self):
        r = self.receipt
        files = ["lib.rs", "module.rs"]
        (self.out / "module.rs").write_text("module")
        r["sources"].append({"relative_path": "module.rs", "sha256": rt.sha(self.out / "module.rs")})
        r["configuration"].update(pointer_bits=64, debug_assertions=False, declared_source_files=files,
                                  panic="unwind", crate_root="lib.rs")
        with self.assertRaises(ValueError):
            rt.check_receipt(r, self.out, v2_sources=files)
        r["audit"]["canonicalRoot"] += "V2"
        rt.check_receipt(r, self.out, v2_sources=files)
        for override in ({"pointer_bits": 32}, {"debug_assertions": True}, {"panic": "abort"},
                         {"declared_source_files": ["lib.rs"]}, {"crate_root": "module.rs"}):
            with self.subTest(override=override), self.assertRaises(ValueError):
                rt.check_receipt(dict(r, configuration=dict(r["configuration"], **override)),
                                 self.out, v2_sources=files)
        (self.out / "module.rs").write_text("drift")
        with self.assertRaises(ValueError):
            rt.check_receipt(r, self.out, v2_sources=files)

    def test_rejects_drift(self):
        for key, value in (
            ("status", "tainted_selected_unit_verified"), ("taint_reasons", ["unpinned_lean"]),
            ("experimental", False), ("candidate_features", []),
            ("candidate_features", ["mir_ast", "mir_semantics", "memory"]),
            ("observed_anneal_unstable_features", []),
            ("audit.theorem", "Proof.other"), ("audit.specification", "Spec.other"),
            ("audit.canonicalRoot", "Trusted.MirSemantics.UnitTheoremV2"),
            ("audit.exactType", False), ("audit.replay", False),
            ("audit.sorryDeclarations", ["Proof.hole"]), ("audit.kernelsPassed", ["lean4"]),
            ("audit.kernelsPassed", "con-ron"), ("audit.replayedDeclarations", 0),
            ("configuration.edition", "2021"), ("selected", [{"path": "fits"}]),
            ("elaboration_sandbox", "none"), ("schema_version", 2),
            ("scope.roots", ["fits"]), ("selected", []), ("audit.axioms", ["sorryAx"]),
            ("configuration.overflow_checks", True), ("configuration.target", "aarch64"),
            ("audit.sources", []), ("spec_warnings", ["vacuous"]), ("sources", []),
        ):
            with self.subTest(field=key), self.assertRaises(ValueError):
                r = copy.deepcopy(self.receipt)
                parent, _, name = key.rpartition(".")
                (r[parent] if parent else r)[name] = value
                rt.check_receipt(r, self.out)

    def test_exact_feature_provenance(self):
        features = self.receipt["observed_anneal_unstable_features"]
        features.reverse()
        rt.check_receipt(self.receipt, self.out)
        for bad in (features[:-1], features + features[:1],
                    features + [{"id": "memory", "source": "cartridge"}],
                    [dict(f, source="cartridge") for f in features]):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                rt.check_receipt(dict(self.receipt, observed_anneal_unstable_features=bad), self.out)

    def test_artifact_inspection_failure_blocks_success(self):
        def fake_run(cwd, *cmd, **kwargs):
            if cmd[:2] == ("git", "rev-parse"):
                return rt.ANNEAL + "\n"
            if "verify" in cmd:
                (self.out / "anneal.json").write_text("{}")
            if "inspect" in cmd:
                self.assertIn("--require-exact-artifacts", cmd)
                self.assertIn("--require-untainted", cmd)
                self.assertIn("--require-containment", cmd)
                self.assertIn("--verify-artifacts", cmd)
                self.assertEqual(cmd[cmd.index("--verify-artifacts") + 1], str(self.out / "mir"))
                allowed = cmd[cmd.index("--allow-anneal-unstable") + 1].split(",")
                self.assertCountEqual(allowed, ["capture_alpha", "mir_ast", "mir_semantics"])
                raise RuntimeError("artifact mismatch")
            return ""

        with (
            patch.object(rt.sys, "platform", "linux"),
            patch.object(rt.platform, "machine", return_value="x86_64"),
            patch.object(rt, "run", side_effect=fake_run),
            patch.object(rt, "check_receipt"),
            self.assertRaisesRegex(RuntimeError, "artifact mismatch"),
        ):
            rt.anneal(self.out, self.out)

    def test_rejects_stale_files(self):
        for name in ("lib.rs", "mir/request.json", "Spec.lean", "Proof.lean"):
            with self.subTest(file=name):
                (self.out / name).write_text("changed")
                with self.assertRaises(ValueError):
                    rt.check_receipt(self.receipt, self.out)
                (self.out / name).write_text(name)

    def test_no_cross_target_receipt(self):
        for name in ("fits", "remaining"):
            with self.assertRaisesRegex(ValueError, "different MIR scope"):
                rt.check_receipt(self.receipt, self.out, name)

    def test_missing_evidence(self):
        for key in ("request_sha256", "audit", "selected", "sources"):
            receipt = dict(self.receipt)
            del receipt[key]
            with self.assertRaises(KeyError):
                rt.check_receipt(receipt, self.out)
