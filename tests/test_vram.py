"""Scope policy only. Synthetic statuses do not constitute proof evidence."""
import sys
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import check_vram as vr
import check_vram_units as units


class ScopeTests(unittest.TestCase):
    def setUp(self):
        self.captures = {k: [0, "captured", []] for k in vr.REQUIRED_PLANNERS}
        self.proofs = {k: "selected_unit_verified" for k in vr.REQUIRED_PLANNERS | vr.REQUIRED_LEAVES}

    def test_complete(self):
        self.assertEqual(vr.missing_evidence(self.captures, self.proofs), {"proof": [], "capture": []})

    def test_reduced_schedule(self):
        del self.captures["live/solve_vram_plan"]
        del self.proofs["gen/memory_plan_fits"]
        del self.proofs["room"]
        with patch.object(vr, "LIVE", ()), patch.object(vr, "PRIMITIVES", ()):
            self.assertEqual(vr.missing_evidence(self.captures, self.proofs),
                             {"capture": ["live/solve_vram_plan"], "proof": ["gen/memory_plan_fits", "room"]})

    def test_projection_is_not_a_receipt(self):
        key = "live/effective_memory_budget"
        self.proofs[key] = "exact_budget"
        self.captures[key] = [1, "unsupported", []]
        self.assertEqual(vr.missing_evidence(self.captures, self.proofs),
                         {"capture": [key], "proof": [key]})


class UnitScopeTests(unittest.TestCase):
    def test_solver_and_baseline_separation(self):
        keys = units.EXPECTED | {"guarded/solve_vram_plan", "live/max_fit_layers", "option"}
        captures = dict.fromkeys(keys, "typed")
        receipts = {k: {"status": "selected_unit_verified", "kernels": ["con-ron"],
                        "theorem": "Trusted.MirSemantics.UnitTheoremV2"} for k in keys}
        self.assertEqual(units.missing_units(captures, receipts),
                         ["live/solve_vram_plan"])
        for k in units.EXPECTED:
            with self.subTest(key=k), self.assertRaises(ValueError):
                units.missing_units(captures, {key: val for key, val in receipts.items() if key != k})
        receipts["live/memory_plan_fits"]["kernels"] = []
        with self.assertRaises(ValueError):
            units.missing_units(captures, receipts)

    def test_static_admission_cannot_replace_a_solver_proof(self):
        keys = units.EXPECTED | {"live/solve_vram_plan"}
        captures = dict.fromkeys(keys, "typed")
        receipts = {k: {"status": "selected_unit_verified", "kernels": ["con-ron"],
                        "theorem": "Trusted.MirSemantics.UnitTheoremV2"} for k in keys}
        self.assertEqual(units.missing_units(captures, receipts), [])
        receipts["live/solve_vram_plan"]["theorem"] = "BodyStaticAdmittedV2"
        self.assertEqual(units.missing_units(captures, receipts), ["live/solve_vram_plan"])
        receipts["inline/solve_vram_plan"]["status"] = "proof_failed"
        with self.assertRaises(ValueError):
            units.missing_units(captures, receipts)


class NativeSolverTests(unittest.TestCase):
    def setUp(self):
        self.manifest = {
            "configuration": {},
            "unsupported": [],
            "program": {
                "scope": {"kind": "selected_unit", "roots": ["vram_admission::solve_vram_plan"]},
                "mir_profile_version": 2,
                "bodies": [{"identity": "rust-path-v1::" + name, "blocks": [{}]}
                           for name in units.SOLVER_BODIES["live"]],
            },
        }

    def test_all_bodies_required(self):
        units.check_solver_capture(self.manifest, "live")
        bodies = self.manifest["program"]["bodies"]
        bodies[-1]["is_external"] = True
        with self.assertRaises(ValueError):
            units.check_solver_capture(self.manifest, "live")
        bodies.pop()
        with self.assertRaises(ValueError):
            units.check_solver_capture(self.manifest, "live")

    def test_reject_stubs_and_wrong_scope(self):
        self.manifest["configuration"]["assumed_stubs"] = ["max_fit_layers"]
        with self.assertRaises(ValueError):
            units.check_solver_capture(self.manifest, "live")
        self.manifest["configuration"].clear()
        self.manifest["program"]["scope"]["roots"] = ["solve_vram_plan"]
        with self.assertRaises(ValueError):
            units.check_solver_capture(self.manifest, "live")

    def test_mismatched_helper(self):
        self.manifest["program"]["bodies"][-1]["identity"] = "rust-path-v1::guarded::max_fit_layers"
        with self.assertRaises(ValueError):
            units.check_solver_capture(self.manifest, "live")

    def test_incomplete_extension_configuration(self):
        with patch.dict("os.environ", {}, clear=True):
            self.assertEqual(units.extension.configured(None), (None, None))
        for option in ("VRAM_ANNEAL_BIN", "VRAM_ANNEAL_EXTENSION"):
            with self.subTest(option=option), patch.dict("os.environ", {option: "only"}, clear=True):
                with self.assertRaises(ValueError):
                    units.extension.configured(None)

    def test_replay_counts(self):
        data = {"synthetic": {"B": 972, "A": 653, "R": 447, "U": 540}, "measured": [""] * 4,
                "mutations": {"equal": [20], "double": [117], "resident": [272]}}
        units.check_regression(2616, data)
        with self.assertRaises(ValueError):
            units.check_regression(2615, data)
        data["mutations"]["resident"] = [0]
        with self.assertRaises(ValueError):
            units.check_regression(2616, data)
