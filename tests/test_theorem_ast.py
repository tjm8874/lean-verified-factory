"""A theorem lock covers all binders and the proposition, never the proof."""

import hashlib
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_lean_spec_faithfulness as mutation
import check_theorem_locks as locks

BASE = "theorem bound (n : Nat) : let y := n + 0; y = n := by rfl\n"


class TheoremAstTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.source = self.root / "Bound.lean"
        self.lock = self.root / "locks.json"

    def cli(self, *args, code=0):
        p = subprocess.run(
            [
                sys.executable,
                str(ROOT / "scripts/check_theorem_locks.py"),
                str(self.root),
                "--locks",
                str(self.lock),
                *args,
            ],
            capture_output=True,
            text=True,
            timeout=90,
            check=False,
        )
        self.assertEqual(p.returncode, code, p.stdout + p.stderr)
        return p

    def test_compiled_let_body_and_conclusion_cannot_reuse_lock(self):
        for source, code in (
            (BASE, 0),
            (BASE.replace("by rfl", "by exact rfl"), 0),
            (BASE.replace("y = n := by rfl", "y ≥ n := Nat.le_refl n"), 1),
            ("theorem bound (n : Nat) : let y := n + 1; y ≥ n := Nat.le_succ n\n", 1),
        ):
            with self.subTest(source=source):
                self.source.write_text(source)
                subprocess.run(["lean", str(self.source)], check=True, timeout=60)
                if source == BASE:
                    self.cli("--generate")
                result = json.loads(self.cli("--json", code=code).stdout)
                if code:
                    self.assertEqual(result["findings"][0]["rule"], "signature_drift")
                    r = mutation.run_spec_premise_mutation(
                        self.root,
                        self.lock,
                        lambda *_: self.fail("stale locks reached mutation"),
                    )
                    self.assertEqual(r["status"], "FAIL")
                    self.assertIn("signature_drift", r["detail"])
                else:
                    self.assertEqual(result["status"], "PASS")
        sig = json.loads(self.lock.read_text())["locks"][0]["signature"]
        self.assertEqual(sig, "(n : Nat) : let y := n + 0; y = n")

    def test_legacy_truncated_lock_fails_and_simple_one_still_verifies(self):
        self.source.write_text(BASE + "theorem flat (x : Nat) : x = x := rfl\n")
        for name, sig, expected in (
            ("bound", "(n : Nat) : let y", "FAIL"),
            ("flat", "(x : Nat) : x = x", "PASS"),
        ):
            data = {
                "locks": [
                    {
                        "theorem": name,
                        "statement_sha256": hashlib.sha256(sig.encode()).hexdigest(),
                    }
                ]
            }
            self.assertEqual(locks.verify_locks(self.root, data)["status"], expected)

    def test_literal_whitespace_attributes_and_nested_assignments(self):
        self.source.write_text(
            "/- theorem ghost : False := nope -/\n"
            "@[simp] private theorem «上限» (n : Nat := 0) /- := /- nested -/ -/ :\n"
            "  let x := n; let y := x; y = n := by rfl\n"
            'lemma literal : "a  := -- /- b" = "a  := -- /- b" := rfl\n'
            "theorem cases : ∀ n : Nat, n = n\n  | _ => rfl\n"
        )
        result = locks.extract_theorem_signatures(self.root)
        self.assertEqual(set(result), {"«上限»", "literal", "cases"})
        self.assertEqual(
            result["«上限»"]["signature"],
            "(n : Nat := 0) : let x := n; let y := x; y = n",
        )
        self.assertEqual(result["cases"]["signature"], ": ∀ n : Nat, n = n")
        self.assertEqual(
            result["literal"]["signature"], ': "a  := -- /- b" = "a  := -- /- b"'
        )
        self.source.write_text(self.source.read_text().replace("a  :=", "a :="))
        self.assertNotEqual(
            result["literal"]["sha256"],
            locks.extract_theorem_signatures(self.root)["literal"]["sha256"],
        )

    def test_no_partial_inventory_or_overwrite_on_parser_error(self):
        self.source.write_text(BASE)
        self.cli("--generate")
        locked = self.lock.read_bytes()
        for broken in (
            "theorem bad (x : Nat) : let t := x; t = x\n",
            "theorem bad : True :=\n",
            "#exit\ntheorem skipped : True := trivial\n",
        ):
            with self.subTest(broken=broken):
                self.source.write_text(BASE + broken)
                self.cli("--generate", code=1)
                self.assertEqual(self.lock.read_bytes(), locked)
                result = json.loads(self.cli("--json", code=1).stdout)
                self.assertEqual(result["findings"][0]["rule"], "invalid_locks")

    def test_no_parser_no_lock(self):
        self.source.write_text(BASE)
        with (
            patch.dict(os.environ, {"PATH": str(self.root)}),
            self.assertRaisesRegex(ValueError, "Lean"),
        ):
            locks.extract_theorem_signatures(self.root)

    def test_parsing_does_not_run_candidate_commands_or_imports(self):
        sentinel = self.root / "ran"
        self.source.write_text(
            f'import UnknownPackage\n#eval IO.FS.writeFile {json.dumps(str(sentinel))} "executed"\n'
            + BASE
        )
        result = locks.extract_theorem_signatures(self.root)
        self.assertIn("bound", result)
        self.assertFalse(sentinel.exists())


if __name__ == "__main__":
    unittest.main()
