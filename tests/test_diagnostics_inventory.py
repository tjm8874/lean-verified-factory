import json
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import ci_diagnostics as ci
import generation_rate as gr


class InventoryTests(unittest.TestCase):
    def test_summary_and_artifact_drift(self):
        rows = json.loads((gr.HERE / "inventory.json").read_text())
        self.assertEqual(gr.render(rows), (gr.HERE / "summary.md").read_text())
        for r in rows:
            self.assertEqual(r["commit"], gr.PINS[r["repo"]][0])
            self.assertEqual(round(100 * r["covered"] / r["total"], 2), r["pct"])
        data = {gr.BASE: json.dumps(dict(repo_name="LeanRein", status="PASS",
                        critical_domain=dict(decisions=dict(total=2, lean_guarded=1,
                             unverified=1, theorem_anchored=0, branches={"lean_guarded": 1},
                             loops={"lean_guarded": 0}),
                             functions=dict(loc_total=4, ssot_wired_loc_pct=75)))).encode(),
                gr.PINS["LeanRein"][1]: b"generated content"}
        before = gr.row("LeanRein", data.__getitem__)
        data[gr.PINS["LeanRein"][1]] += b" edited"
        with self.assertRaisesRegex(ValueError, "drift"):
            gr.verify(gr.row("LeanRein", data.__getitem__), before)


class DiagnosticsTests(unittest.TestCase):
    def test_archives_and_threshold(self):
        path = ROOT / "examples/ci-diagnostics"
        data = json.loads((path / "cases.json").read_text())
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "drafts"
            report = ci.report(data, out)
            self.assertEqual(report, json.loads((path / "report.json").read_text()))
            self.assertEqual([d["kind"] for d in report["diagnoses"]],
                             ["generation", "deterministic", "test", "unknown"])
            self.assertEqual(len(list(out.iterdir())), 3)
            case = data["failures"][2]
            case["retry"]["log"] = case["log"].replace("FAILED", "ok")
            self.assertEqual(ci.diagnose(case)["kind"], "flake")
            self.assertIsNone(ci.diagnose(case)["proposal"])
            del case["retry"]
            self.assertIsNone(ci.diagnose(case)["proposal"])
            case["retry"] = {"sha": "0" * 40, "log": case["log"]}
            self.assertIsNone(ci.diagnose(case)["proposal"])
            case["log"] += "\n" + data["failures"][0]["log"]
            self.assertIsNone(ci.diagnose(case)["proposal"])

    def test_observation_window_and_late_recurrence(self):
        def check(i, result="pass", scope="job"):
            return dict(sequence=i, outcome=result, scope=scope)
        runs = [check(1), check(2), check(2), check(3, scope="other"), check(4, "inconclusive")]
        application = dict(key="a" * 64, scope="job", applied_after=1, checks=runs)
        self.assertEqual(ci.followup([application], 2)["counts"]["pending"], 1)
        runs.append(check(5))
        self.assertEqual(ci.followup([application], 2)["counts"]["confirmed"], 1)
        runs.append(check(6, "recurrence"))
        self.assertEqual(ci.followup([application], 2)["counts"],
                         dict(pending=0, confirmed=0, recurred=1))
        runs.append(check(6))
        with self.assertRaises(ValueError):
            ci.followup([application], 2)
