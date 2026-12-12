"""Scope policy only. Synthetic statuses do not constitute proof evidence."""
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import check_vram as vr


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
