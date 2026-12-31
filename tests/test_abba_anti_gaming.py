import json
from pathlib import Path
import subprocess
import sys
import unittest

SCRIPTS = Path(__file__).resolve().parents[1] / "scripts"
sys.path.insert(0, str(SCRIPTS))
from abba_gate import evaluate_abba, terminal_metric


class ABBA(unittest.TestCase):
    def test_discrimination(self):
        for b, want in [(101, "PASS"), (102, "PASS"), (100, "FAIL")]:
            if evaluate_abba([100]*6, [b]*6, True, 1, 1)["status"] != want:
                self.fail("ABBA threshold mismatch")

    def test_required_pair(self):
        import tempfile
        from guard_mutation_test import run_guard_mutations
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            catalog = root / "guards.toml"
            catalog.write_text('required_pairs=["gain"]\n')
            self.assertEqual(run_guard_mutations(catalog, root)["status"], "FAIL")
            catalog.write_text(catalog.read_text() + """[[pair]]
id="gain"
file="metric.py"
target="x >= y"
test_cmd="python3 -c 'pass'"
expected_failure_line="threshold"
""")
            (root / "metric.py").write_text("x >= y")
            report = run_guard_mutations(catalog, root)
            self.assertEqual(report["survived"], 2)
            self.assertTrue(all(r["reference_sha256"] != r["mutant_sha256"] for r in report["results"]))

    def test_exact_boundaries(self):
        for high in (True, False):
            for a in range(1, 101):
                b = a * (101 if high else 99) / 100
                self.assertEqual(evaluate_abba([a]*6, [b]*6, high, 1, 1)["status"], "PASS")
        for b, status in [("10.0999999999999999999999", "FAIL"), ("10.100000000000000000001", "PASS")]:
            self.assertEqual(evaluate_abba([10]*6, [b]*6, True, 1, 1)["status"], status)
        for a, b in [(0, 1), (1, float("inf")), (float("nan"), 0)]:
            with self.assertRaises(ValueError):
                evaluate_abba([a], [b], True, 0, 1)

    def test_strict_metric(self):
        for text in ['END {"metric":1}\nnoise', 'END {"metric":1}\nEND {"metric":2}',
                     'END {"metric":1,"metric":2}', 'END {"metric":NaN}', 'END {"metric":true}']:
            with self.assertRaises(ValueError):
                terminal_metric(text, "END ")
        self.assertEqual(evaluate_abba([10]*8, [11]*6+[1]*2, True, 0, 1, 3)["status"], "FAIL")

    def test_trial_hooks(self):
        import tempfile
        with tempfile.TemporaryDirectory() as folder:
            base = [sys.executable, SCRIPTS / "abba_gate.py", "--pairs", "4", "--json",
                    "--cmd-a", """echo 'END {"metric":10}'""", "--cmd-b", """echo 'END {"metric":9}'""",
                    "--metric-sentinel", "END ", "--require-sigma", "3", "--reset-cmd",
                    'echo "$ABBA_ARM$ABBA_TRIAL" >> resets']
            for check, status in [('grep -q metric', "PASS"), ('test "$ABBA_ARM" = A', "FAIL")]:
                result = subprocess.run([*base, "--verify-cmd", check], cwd=folder, capture_output=True)
                self.assertEqual(json.loads(result.stdout)["status"], status)
                self.assertEqual(result.returncode, int(status == "FAIL"))
            self.assertEqual((Path(folder)/"resets").read_text().splitlines(),
                             [f"{arm}{i}" for i,arm in enumerate("ABBA"*4)] + ["A0", "B1"])


if __name__ == "__main__":
    unittest.main()
