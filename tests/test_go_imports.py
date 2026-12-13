"""Dependency changes must not require a second list of LeanRein modules."""
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))

import go_ssot as ssot


class LeanImportsTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(prefix="factory deps ")
        self.addCleanup(temp.cleanup)
        self.top = Path(temp.name).resolve()
        self.spec = self.top / "src/spec"
        self.deps = {
            "LeanRein/SSOTIr.lean": ["LeanRein/Extra/Decision.lean"],
            "LeanRein/Extra/Decision.lean": ["LeanRein/Extra/Threshold.lean"],
            "LeanRein/Extra/Threshold.lean": [],
            "LeanRein/Emit.lean": ["LeanRein/SSOTIr.lean"],
            "LeanRein/OracleCli.lean": ["LeanRein/Extra/Decision.lean", "LeanRein/SSOTIr.lean"],
            "LeanRein/Unused.lean": ["LeanRein/Missing.lean"],
        }
        for name in self.deps:
            p = self.spec / name
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(name)

    def scan(self, cwd, cmd, option, name, *, env):
        self.assertEqual((cwd, cmd, option), (self.spec, "lean", "--src-deps"))
        self.assertEqual(env["LEAN_SRC_PATH"], str(self.spec))
        # Lean also reports its toolchain's Init source (sometimes twice).
        return "\n".join([str(self.top / "lean/Init.lean")] * 2 +
                         [str(self.spec / dep) for dep in self.deps[name]])

    def test_compile_transitive_diamond_once_skip_unused_sources(self):
        dest = self.top / "out"
        with patch.object(ssot, "run", side_effect=self.scan) as scan, \
                patch.object(ssot, "compile_lean") as compile_module:
            names = ssot.build_spec(self.top / "src", dest, self.top / "lib")
        self.assertEqual(names, ["LeanRein/Extra/Threshold.lean", "LeanRein/Extra/Decision.lean",
                                 "LeanRein/SSOTIr.lean", "LeanRein/Emit.lean", "LeanRein/OracleCli.lean"])
        self.assertEqual([c.args[2] + ".lean" for c in compile_module.call_args_list], names)
        self.assertEqual(scan.call_count, len(names))
        self.assertFalse((dest / "LeanRein/Unused.lean").exists())
        for name in names:
            self.assertEqual((dest / name).read_text(), name)

    def test_missing_file_or_cycle_stops_before_compilation(self):
        for name, msg in (("LeanRein/SSOTIr.lean", "cyclic"), ("LeanRein/Absent.lean", "missing")):
            self.deps["LeanRein/Extra/Threshold.lean"] = [name]
            with patch.object(ssot, "run", side_effect=self.scan), \
                    patch.object(ssot, "compile_lean") as compile_module, self.assertRaisesRegex(ValueError, msg):
                ssot.build_spec(self.top / "src", self.top / "out", self.top / "lib")
            compile_module.assert_not_called()

    def test_local_module_cannot_replace_factory_bridge(self):
        (self.spec / "Bridge.lean").write_text("unexpected module")
        self.deps["LeanRein/SSOTIr.lean"] = ["Bridge.lean"]
        with patch.object(ssot, "run", side_effect=self.scan), self.assertRaisesRegex(ValueError, "unsupported"):
            ssot.spec_sources(self.spec, self.top / "lib")


if __name__ == "__main__":
    unittest.main()
