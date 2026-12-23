"""Kernel-level negative controls for #79."""

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PROJECT = ROOT / "examples/layer-certificate"
sys.path.insert(0, str(ROOT / "scripts"))
from layer_certificate import propose, replay
from proof_receipt import verify
from proof_routing import recommendation


class Receipt(unittest.TestCase):
    def test_solver(self):
        formulas = json.loads((PROJECT / "formulas.json").read_bytes())
        certificates = json.loads((PROJECT / "sample.pbcert.json").read_bytes())
        self.assertEqual([propose(f) for f in formulas], certificates)
        self.assertEqual(replay(formulas, certificates)["checked"], 3)
        for bad in ({"unsat": True}, {"maximum": 6}, {"maximum": 8}):
            with self.assertRaisesRegex(ValueError, "decide|false"):
                replay(formulas[:1], [bad])
        for bad in ({"maximum": True}, {"unsat": 1}, {"maximum": "0"}, {"maximum": -1}):
            with self.assertRaises(ValueError):
                replay(formulas[:1], [bad])

    def test_comparison_sample(self):
        from check_vram_solver import certify_sample

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "inputs.txt").write_text("".join(
                f"{n} 3 21 {min(n, 7)}\n" for n in range(80)))
            self.assertEqual(certify_sample(root)["checked"], 64)
            formulas = json.loads((root / "formulas.json").read_bytes())
            self.assertEqual([formulas[i]["layers"] for i in (0, -1)], [0, 79])

    def test_gate_negative_controls(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            locks = json.loads((PROJECT / "theorem_locks.json").read_bytes())
            for name, expected in (("exhaust", "non_terminating"), ("drop", "incomplete inventory")):
                if name == "drop":
                    locks["locks"].pop()
                pin = root / "theorem_locks.json"
                pin.write_text(json.dumps(locks))
                receipt = root / name
                env = dict(os.environ, LEAN_SPEC_DIR=str(PROJECT), PROOF_RECEIPT=str(receipt),
                           THEOREM_LOCKS_FILE=str(pin), PROOF_HEARTBEATS="1")
                proc = subprocess.run(["bash", str(ROOT / "scripts/check_all_gates.sh")],
                                      env=env, capture_output=True, text=True, timeout=60)
                self.assertNotEqual(proc.returncode, 0)
                self.assertTrue(receipt.exists(), proc.stdout + proc.stderr)
                result = json.loads(receipt.read_bytes())
                self.assertEqual(result["status"], "FAIL")
                self.assertEqual(result["failure"], expected)
        row = dict(kind="UNKNOWN", evidence="maximum number of heartbeats (1) has been reached")
        self.assertEqual(recommendation(row)["cause"], "non_terminating")

    def test_keep_obligations_while_filtering(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            src = root / "Spec.lean"
            src.write_text("""theorem dummy (x : Nat) : x = x := by rfl
theorem easy (x : Nat) : 0 + x = x := by simp
theorem boundary (x y : Nat) (h : x + 2 ≤ y) : x < y := by omega
""")
            locks = root / "locks.json"
            subprocess.run([sys.executable, str(ROOT / "scripts/check_theorem_locks.py"),
                            str(root), "--generate", "--locks", str(locks)], check=True, timeout=60)
            result = verify(root, locks.read_bytes(), 200000, 90, ["dummy", "easy", "boundary"])
            self.assertEqual(result["status"], "PASS", result)
            self.assertEqual(result["trivial"], {"dummy": "rfl", "easy": "simp"})
            self.assertEqual(list(result["candidates"]), ["boundary"])
            self.assertEqual(len(result["obligations"]), 3)
            self.assertTrue(all(r["complete"] and r["sound"] for r in result["obligations"].values()))
