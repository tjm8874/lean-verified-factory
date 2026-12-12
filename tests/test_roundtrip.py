"""Receipt policy tests use synthetic metadata. No fixture certifies a Rust program."""
import copy
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import check_roundtrip as rt  # noqa: E402


class ReceiptTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.out = Path(tmp.name)
        (self.out / "mir").mkdir()
        for name in ("mir/request.json", "lib.rs", "Spec.lean", "Proof.lean"):
            (self.out / name).write_text(name)
        self.receipt = {
            "schema_version": 3, "status": "selected_unit_verified", "experimental": False,
            "elaboration_sandbox": "linux_bwrap", "taint_reasons": [],
            "configuration": {"target": "x86_64-unknown-linux-gnu", "crate_name": "roundtrip",
                              "overflow_checks": False},
            "scope": {"kind": "selected_unit", "roots": ["add"]},
            "selected": [{"path": "add"}],
            "request_sha256": rt.sha(self.out / "mir/request.json"),
            "sources": [{"relative_path": "lib.rs", "sha256": rt.sha(self.out / "lib.rs")}],
            "audit": {"axioms": ["propext"], "sources": [
                {"module": m, "role": role, "sourceSha256": rt.sha(self.out / (m + ".lean"))}
                for m, role in (("Proof", "proof"), ("Spec", "specification"))]},
        }

    def test_accepts_matching_scope(self):
        rt.check_receipt(self.receipt, self.out)

    def test_rejects_drift(self):
        for key, value in (
            ("status", "tainted_selected_unit_verified"), ("taint_reasons", ["unpinned_lean"]),
            ("experimental", True), ("elaboration_sandbox", "none"), ("schema_version", 2),
            ("scope.roots", ["fits"]), ("selected", []), ("audit.axioms", ["sorryAx"]),
            ("configuration.overflow_checks", True), ("configuration.target", "aarch64"),
            ("audit.sources", []), ("spec_warnings", ["vacuous"]), ("sources", []),
        ):
            with self.subTest(field=key), self.assertRaises(ValueError):
                r = copy.deepcopy(self.receipt)
                parent, _, name = key.rpartition(".")
                (r[parent] if parent else r)[name] = value
                rt.check_receipt(r, self.out)

    def test_rejects_stale_files(self):
        for name in ("lib.rs", "mir/request.json", "Spec.lean", "Proof.lean"):
            with self.subTest(file=name):
                (self.out / name).write_text("changed")
                with self.assertRaises(ValueError):
                    rt.check_receipt(self.receipt, self.out)
                (self.out / name).write_text(name)
