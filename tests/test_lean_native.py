"""Use a real Lean build for all proof, compiler IR and executable controls."""

import copy
import hashlib
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = ROOT / "examples/lean-native"
sys.path.insert(0, str(ROOT / "scripts"))
import check_lean_native as native


class Project(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.project = self.root / "project"
        shutil.copytree(EXAMPLE, self.project, ignore=shutil.ignore_patterns(".lake"))
        self.out = self.root / "result"
        self.path = self.project / native.MANIFEST
        self.manifest = json.loads(self.path.read_bytes())

    def save(self):
        self.path.write_text(json.dumps(self.manifest))

    def dependency(self):
        vendor = self.project / "vendor/example"
        vendor.mkdir(parents=True)
        (vendor / "lakefile.toml").write_text('name = "example"\n[[lean_lib]]\nname = "Example"\n')
        (vendor / "Example.lean").write_text(
            "def sampleLimit : Nat := 3\naxiom unsupported : False\n"
        )
        with (self.project / "lakefile.toml").open("a") as f:
            f.write('\n[[require]]\nname = "example"\npath = "vendor/example"\n')
        self.manifest["dependencies"] = [
            {
                "name": "example",
                "path": "vendor/example",
                "sha256": native.tree_hash(native.snapshot(vendor)),
                "boundary": "External data only. No policy or proof may rely on its axiom.",
            }
        ]
        self.save()
        return vendor

    def reject(self, message):
        with self.assertRaisesRegex(ValueError, message):
            native.verify(self.project, self.out)
        self.assertFalse(self.out.exists())


class ManifestTests(Project):
    def test_closed_schema_and_bad_evidence(self):
        def bad(field, value, group=None):
            doc = copy.deepcopy(self.manifest)
            row = doc[group][0] if group else doc
            row[field] = value
            with self.subTest(field=field, value=value), self.assertRaises(ValueError):
                native.parse_manifest(json.dumps(doc).encode())

        bad("schema", True)
        bad("module", "Main\n#eval 1")
        bad("target", "../bin")
        bad("build", ["other"])
        bad("rules", [])
        bad("rules", self.manifest["rules"] * 2)
        bad("rule", "Quota.dispatch", "rules")
        bad("theorems", [], "rules")
        bad("theorems", ["a", "a"], "rules")
        bad("probes", [])
        bad("probes", self.manifest["probes"][:2])
        bad("probes", self.manifest["probes"] * 2)
        bad("session", "../x", "probes")
        bad("args", [1], "probes")
        bad("exit", False, "probes")
        bad("exit", -1, "probes")
        bad("stdin", "\0", "probes")
        with self.assertRaisesRegex(ValueError, "duplicate JSON field"):
            native.parse_manifest(b'{"schema": 1, "schema": 2}')

    def test_wrong_pin_or_entry_is_rejected_before_build(self):
        with patch.object(native, "lake") as run:
            self.manifest["module"] = "Quota.Policy"
            self.save()
            self.reject("root module")
            (self.project / "lean-toolchain").write_text("leanprover/lean4:stable\n")
            self.reject("expected leanprover")
            run.assert_not_called()

    def test_build_path_override_does_not_escape_clean_copy(self):
        lake = self.project / "lakefile.toml"
        lake.write_text('buildDir = "../other"\n' + lake.read_text())
        with patch.object(native, "lake") as run:
            self.reject("expected fields")
            run.assert_not_called()

    def test_dependency_tree_rejects_drift_and_symlinks(self):
        vendor = self.dependency()
        cache = vendor / ".lake"
        cache.mkdir()
        (cache / "stale").write_text("old")
        result = subprocess.run(
            [sys.executable, "-B", native.__file__, "--hash-dependency", vendor],
            text=True,
            capture_output=True,
            check=True,
        )
        self.assertEqual(result.stdout.strip(), self.manifest["dependencies"][0]["sha256"])
        (vendor / "extra.c").write_text("int x;")
        self.reject("digest mismatch")
        (vendor / "alias").symlink_to(vendor / "Example.lean")
        self.reject("symlink")
        del self.manifest["dependencies"]
        self.save()
        self.reject("local Lake requirements")

    def test_reject_runtime_escape_and_incomplete_lean_audit(self):
        policy = self.project / "Quota/Policy.lean"
        original = policy.read_text()
        for escape in (
            "sorry",
            "axiom bad : False",
            "@[implemented_by other]",
            '@[extern "other"]',
        ):
            with self.subTest(escape=escape):
                policy.write_text(original + escape + "\n")
                self.reject("axiom audit")
        lib = self.project / ".lake/build/lib/lean"
        lib.mkdir(parents=True)
        (lib / "Main.olean").touch()
        incomplete = {
            "lean_version": "4.36.0",
            "modules": ["Main"],
            "module_counts": {"Main": 1},
            "declarations_checked": 1,
            "rules": [],
        }
        for raw in (b"", b"{}{}", b"{}", json.dumps(incomplete).encode()):
            with patch.object(native, "lake", return_value=raw), self.assertRaises(ValueError):
                native.audit(self.project, self.manifest, {"Main.lean": "ignored"})

    def test_exact_probe_bytes_and_shared_or_isolated_state(self):
        cmd = (
            "from pathlib import Path; import sys; p=Path('state'); "
            "print(p.read_text() if p.exists() else 'fresh'); "
            "p.write_text(sys.stdin.read()); print('log', file=sys.stderr); sys.exit(3)"
        )
        case = {
            "id": "first",
            "stdin": "new",
            "args": ["-c", cmd],
            "stdout": "fresh\n",
            "stderr": "log\n",
            "exit": 3,
        }
        cases = [
            {**case, "session": "one"},
            {**case, "id": "next", "session": "one", "stdout": "new\n"},
            {**case, "id": "separate"},
        ]
        self.assertEqual(native.probes(Path(sys.executable), cases, self.root / "run"), cases)
        for field, wrong in (("exit", 2), ("stdout", "fresh"), ("stderr", "")):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "first " + field):
                native.probes(Path(sys.executable), [{**case, field: wrong}], self.root / field)


class CompiledTests(Project):
    def test_receipt_matches_published_executable_and_ignores_stale_cache(self):
        old = self.project / ".lake/build/bin/quota"
        old.parent.mkdir(parents=True)
        old.write_bytes(b"not a binary")
        proc = subprocess.run(
            [sys.executable, "-B", native.__file__, "--project", self.project, "--out", self.out],
            check=False,
            capture_output=True,
            text=True,
            timeout=180,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        receipt = json.loads((self.out / "receipt.json").read_bytes())
        self.assertEqual(receipt["status"], "PASS")
        self.assertEqual(receipt["mode"], "lean-native")
        self.assertEqual(
            receipt["inputs"][native.MANIFEST], hashlib.sha256(self.path.read_bytes()).hexdigest()
        )
        self.assertEqual(receipt["audit"]["modules"], ["Main", "Quota.Policy"])
        self.assertGreater(receipt["audit"]["declarations_checked"], 0)
        (row,) = receipt["audit"]["rules"]
        self.assertEqual(row["ir_path"], ["main", "Quota.dispatch", "Quota.fits"])
        self.assertEqual(
            [t["name"] for t in row["theorems"]], self.manifest["rules"][0]["theorems"]
        )
        self.assertIn("Quota.fits", row["theorems"][0]["statement"])
        self.assertEqual([p["exit"] for p in receipt["probes"]], [0, 0, 0, 2])
        exe = self.out / receipt["binary"]["path"]
        self.assertEqual(receipt["binary"]["sha256"], hashlib.sha256(exe.read_bytes()).hexdigest())
        self.assertEqual(subprocess.check_output([exe, "10", "1", "10"]), b"deny\n")
        self.assertEqual(old.read_bytes(), b"not a binary")
        with self.assertRaisesRegex(ValueError, "new output"):
            native.verify(self.project, self.out)

    def test_miswired_caller_fails_after_a_successful_proof_and_build(self):
        entry = self.project / "Main.lean"
        entry.write_text(
            entry.read_text().replace('then "allow" else "deny"', 'then "deny" else "allow"')
        )
        self.reject("probe below stdout")

    def test_erased_reference_cannot_hide_a_handwritten_copy(self):
        entry = self.project / "Main.lean"
        entry.write_text(
            entry.read_text().replace(
                "if fits used request limit then",
                "let _unused := fits used request limit\n  if used + request ≤ limit then",
            )
        )
        self.reject("no compiled call from Quota.dispatch to Quota.fits")

    def test_dead_caller_does_not_count_even_with_correct_output(self):
        entry = self.project / "Main.lean"
        entry.write_text(
            entry.read_text().replace(
                "Quota.dispatch used request limit",
                'if used + request ≤ limit then "allow" else "deny"',
            )
        )
        self.reject("no compiled path from main")

    def test_unrelated_theorem_even_with_rule_in_its_proof(self):
        with (self.project / "Quota/Policy.lean").open("a") as f:
            f.write("\ntheorem unrelated : True := by\n  have _ := Quota.boundary 0 0\n  trivial\n")
        self.manifest["rules"][0]["theorems"] = ["unrelated"]
        self.save()
        self.reject("local theorem stating a property")

    def test_declared_dependency_does_not_authorize_its_axioms(self):
        self.dependency()
        policy = self.project / "Quota/Policy.lean"
        policy.write_text(
            "import Example\n"
            + policy.read_text().replace(
                "simp only [fits, decide_eq_true_eq] <;> omega", "exact False.elim unsupported"
            )
        )
        self.reject("unapproved axiom unsupported")

    def test_partial_implementation_behind_a_policy_helper_fails(self):
        policy = self.project / "Quota/Policy.lean"
        policy.write_text(
            """private partial def count (n : Nat) : Nat :=
  if n == 0 then 0 else 1 + count (n - 1)
def helper (n : Nat) := count n
"""
            + policy.read_text().replace("used + request", "helper used + request")
        )
        self.reject("opaque, partial or unsafe policy dependency")

    def test_vendor_reference_is_limited_to_the_application_boundary(self):
        self.dependency()
        policy = self.project / "Quota/Policy.lean"
        policy.write_text(
            "import Example\n"
            + policy.read_text().replace("used + request", "used + sampleLimit + request")
        )
        self.reject("vendored policy dependency")

    def test_compiled_http_callback_across_modules_with_a_local_dependency(self):
        # In-memory HTTP requests exercise the handler without opening a network socket.
        self.dependency()
        (self.project / "Quota/Route.lean").write_text("""import Std.Http
import Quota.Policy
open Std Http
namespace Quota
inductive Decision where
  | allow
  | deny
private partial def count (n : Nat) : Nat :=
  if n == 0 then 0 else 1 + count (n - 1)
@[noinline] def dispatch (used request limit : Nat) : String :=
  if fits used request limit then "allow" else "deny"
@[noinline] def route (limit : Nat) : Server.StatelessHandler :=
  Server.Handler.ofFn fun req => Response.ok |>.text (dispatch 0 (count (toString req.line.uri).length) limit)
end Quota
""")
        (self.project / "Main.lean").write_text("""import Quota.Route
import Example
open Std.Http.Internal.Test
def main (args : List String) : IO Unit := do
  let handler := Quota.route sampleLimit
  check "quota" (mkGetClose (args.headD "/")) handler.onRequest fun raw => do
    assertStatus raw "HTTP/1.1 200"
    let body := String.fromUTF8! raw
    if body.endsWith "allow" then IO.println "allow"
    else if body.endsWith "deny" then IO.println "deny"
    else throw (IO.userError body)
""")
        self.manifest["probes"] = [
            {"id": "ok", "args": ["/ab"], "stdout": "allow\n"},
            {"id": "over", "args": ["/abc"], "stdout": "deny\n"},
        ]
        self.save()
        report = native.verify(self.project, self.out)
        path = report["audit"]["rules"][0]["ir_path"]
        self.assertIn("Quota.route", path)
        self.assertEqual(path[-2:], ["Quota.dispatch", "Quota.fits"])
        self.assertEqual(report["dependencies"], self.manifest["dependencies"])
        self.assertTrue(report["audit"]["partial_implementations"])
        self.assertIn("Quota.Decision.ctorIdx", report["audit"]["generated_ctor_indices"])


if __name__ == "__main__":
    unittest.main()
