"""The real Lean inventories, mutants and diagnosis all run against a temporary Lake project."""

import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
SCRIPTS = ROOT / "scripts"
sys.path.insert(0, str(SCRIPTS))

import check_cycle_consistency as cycle
from diagnose_proofs import attach_anchors
from requirement_data import digest, encoded, read_json


class Cycle(unittest.TestCase):
    def test_self_test(self):
        result = subprocess.run(
            [sys.executable, SCRIPTS / "check_cycle_consistency.py", "--self-test"],
            check=False,
            capture_output=True,
            text=True,
            timeout=240,
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("KILL 3/3, false positives 0/3", result.stdout)

    def test_nonstandard_nat_meanings_are_rejected(self):
        # Each mutant elaborates and preserves all visible clause slots. The BEq
        # instance even agrees with ordinary equality throughout the probe range.
        spec = (cycle.EXAMPLE / "Spec.lean").read_text()
        source, _, _ = spec.partition("theorem upper")
        mutants = {
            "lt": source
            + """theorem upper (count : Nat)
    (h : 3 ≤ count ∧ @LT.lt Nat ⟨fun _ _ => False⟩ count 9) (ok : count ≠ 6) :
    count + 1 ≤ 9 ∧ ¬ (count = 6) := by
  exact False.elim h.2
end Window
""",
            "literal": spec.replace(
                "count < 9", "count < (@OfNat.ofNat Nat (nat_lit 9) ⟨10⟩)"
            ).replace(
                "count + 1 ≤ 9", "count + 1 ≤ (@OfNat.ofNat Nat (nat_lit 9) ⟨10⟩)"
            ),
            "le": spec.replace("3 ≤ count", "@LE.le Nat ⟨fun _ _ => True⟩ 3 count"),
            "add": spec.replace(
                "count + 1", "@HAdd.hAdd Nat Nat Nat ⟨fun _ _ => 0⟩ count 1"
            ).replace("⟨h.2, ok⟩", "⟨Nat.zero_le _, ok⟩"),
            "beq": spec.replace(
                "n != 6", "@bne Nat ⟨fun a b => a == b || a == 42⟩ n 6"
            ),
        }
        path = cycle.EXAMPLE / "requirements.json"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            shutil.copyfile(cycle.EXAMPLE / "lakefile.toml", root / "lakefile.toml")
            for name, body in mutants.items():
                with self.subTest(name=name):
                    (root / "Spec.lean").write_text(body)
                    out = root / f"{name}.json"
                    proc = subprocess.run(
                        [
                            sys.executable,
                            SCRIPTS / "check_cycle_consistency.py",
                            root,
                            "--requirements",
                            path,
                            "--requirements-sha256",
                            digest(path.read_bytes()),
                            "--out",
                            out,
                        ],
                        check=False,
                        capture_output=True,
                        text=True,
                        timeout=180,
                    )
                    self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
                    self.assertIn("nonstandard Nat", proc.stderr)
                    self.assertFalse(out.exists())

    def test_inventory_and_local_anchor(self):
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            root = work / "project"
            root.mkdir()
            for name in ("Spec.lean", "lakefile.toml"):
                shutil.copyfile(cycle.EXAMPLE / name, root / name)
            path = cycle.EXAMPLE / "requirements.json"
            out = work / "clause_inventory.json"
            args = [
                sys.executable,
                SCRIPTS / "check_cycle_consistency.py",
                root,
                "--requirements",
                path,
                "--out",
                out,
                "--requirements-sha256",
            ]
            wrong = subprocess.run([*args, "0" * 64], check=False, capture_output=True)
            self.assertEqual(wrong.returncode, 2)
            self.assertFalse(out.exists())
            proc = subprocess.run(
                [*args, digest(path.read_bytes())],
                check=False,
                capture_output=True,
                timeout=240,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            report = read_json(out)
            self.assertTrue(report["passed"])
            first, second, theorem = report["targets"]
            self.assertEqual(theorem["guards"], read_json(path)["targets"][2]["guards"])
            self.assertEqual([len(t["mutants"]) for t in (first, second)], [11, 9])
            for t in (first, second):
                for m in t["mutants"]:
                    w = m["witness"]
                    n = w["input"]
                    self.assertNotEqual(w["original"], w["mutant"])
                    expected = (
                        (3 <= n < 9 and n != 6)
                        if t is first
                        else ("open" if n == 14 or n + 1 < 5 else None)
                    )
                    self.assertEqual(w["original"], expected)
            checked = next(m for m in first["mutants"] if m["path"] == [1, 2, 0])
            self.assertEqual(
                checked["witness"], {"input": 9, "original": False, "mutant": True}
            )

            # A real unsolved goal with a renamed argument and another with a different bound.
            (root / "Failure.lean").write_text("""import Spec

theorem broken (n : Nat) (h : 3 ≤ n ∧ n < 9) (ok : n ≠ 6) :
    n + 1 ≤ 9 ∧ ¬ (n = 6) := by
  skip

theorem changed (n : Nat) : n + 1 ≤ 8 ∧ ¬ (n = 6) := by
  skip
""")
            failed = subprocess.run(
                ["lake", "env", "lean", "Failure.lean"],
                cwd=root,
                check=False,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
            )
            self.assertEqual(failed.returncode, 1, failed.stdout)
            log = work / "build.log"
            log.write_bytes(failed.stdout)
            folder = work / "diagnosis"
            from capture_build import receipt, snapshot
            data = receipt(snapshot(root), log.read_bytes(), 1)
            pinfile = root.parent / "build-receipt.json"
            pinfile.write_bytes(data)
            command = [
                sys.executable,
                SCRIPTS / "diagnose_proofs.py",
                "--receipt", pinfile, "--receipt-sha256", digest(data),
                "--root",
                root,
                "--log",
                log,
                "--exit-code",
                "1",
                "--out",
                folder,
                "--clause-inventory",
                out,
                "--clause-inventory-sha256",
                digest(out.read_bytes()),
            ]
            diagnosis = subprocess.run(
                command, check=False, capture_output=True, timeout=180
            )
            self.assertEqual(diagnosis.returncode, 1, diagnosis.stderr)
            rows = read_json(folder / "report.json")["findings"]
            self.assertEqual([a["name"] for a in rows[0]["anchors"]], ["Window.upper"])
            self.assertEqual(rows[0]["anchors"][0]["guards"], theorem["guards"])
            self.assertFalse(rows[1]["anchors"])
            self.assertIsNone(rows[0]["editable"])
            self.assertIn("Window.upper", (folder / "report.md").read_text())

    def test_refuse_missing_or_stale_evidence(self):
        inventory = {
            "schema": "factory.clause-inventory.v1",
            "passed": False,
            "targets": [],
        }
        with self.assertRaises(ValueError):
            attach_anchors({}, inventory)
        inventory.update(
            passed=True,
            targets=[
                {
                    "kind": "theorem",
                    "module": "Spec",
                    "status": "PASS",
                    "source_sha256": "old",
                }
            ],
        )
        report = {
            "sources": {"Spec.lean": "new"},
            "findings": [{"declaration": "d", "goal": "n < 7"}],
        }
        attach_anchors(report, inventory)
        self.assertNotIn("anchors", report["findings"][0])
        spec = read_json(cycle.EXAMPLE / "requirements.json")
        spec["targets"][0]["name"] = "unsafe\n#eval 2"
        with self.assertRaisesRegex(ValueError, "invalid identifier"):
            cycle.audit(Path("."), spec, digest(encoded(spec)))

    def test_witness_needs_both_lean_and_slot_observations(self):
        row = {"result": ["lt", "$0", 1], "name": "p"}
        # Even a distinguishing Lean result is rejected if its projection disagrees.
        output = "\n".join(
            [json.dumps([True, False])] + [json.dumps([False, False])] * 3
        )
        with (
            patch.object(cycle, "lake", return_value=output),
            self.assertRaisesRegex(ValueError, "mutant/projection mismatch"),
        ):
            cycle.probe(Path("."), "", row, row["result"], 1)
        self.assertEqual(
            list(cycle.mutations(["eq", "$0", 0])), [((0,), "ne"), ((2,), 1)]
        )


if __name__ == "__main__":
    unittest.main()
