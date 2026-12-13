"""Fast policy tests. The integration runner always builds new receipts."""
import copy
import hashlib
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import inspect_codex_archives as archives
import reproduce_codex_cloud as runner
import setup_codex_cloud as setup


def sample(extended):
    names = {
        f"{side}/{name}"
        for side in ["live", "inline"]
        for name in ["solve_vram_plan", "effective_memory_budget", "memory_plan_fits"]
    }
    names.update(f"saturating_{op}/saturating_{op}" for op in ("add", "sub", "mul"))
    names.add("guarded/max_fit_layers")
    failures = {"equal", "double"}
    if extended:
        failures.update(("resident", "none", "full"))
    else:
        names.remove(runner.LIVE)
    def failure(path):
        reason = "bb0 terminator: unsupported core call `core::num::<impl usize>::checked_div`"
        return [1, "unsupported", [{"path": path, "reason": reason}]]

    return {
        "proofs": {key: {"status": "selected_unit_verified", "kernels": ["con-ron"],
                         "theorem": "Trusted.MirSemantics.UnitTheoremV2"} for key in names},
        "captures": {**dict.fromkeys(names, "typed"), runner.LIVE: "typed" if extended else "unsupported"},
        "missing": [] if extended else [runner.LIVE],
        "baseline": {runner.LIVE: failure("vram_admission::max_fit_layers"), "minimal": failure("checked")},
        "extension": {"extension": setup.EXT, "model": setup.MODEL, "patch": setup.PATCH} if extended else None,
        "bridges": {"live": {"original": "hash"}, "inline": {}} if extended else {},
        "negative": dict.fromkeys(failures, "proof_failed"),
        "variant_rows_per_build": 2616,
        "execution": {"measured": ["x"] * 4, "synthetic": {"B": 2612},
                      "mutations": {"equal": [20], "double": [117], "resident": [272]}},
        "additional": {"rows": 12, "restored": True, "none_to_zero": [1], "full_strict": [3, 9, 11]},
    }


class MatrixTests(unittest.TestCase):
    def test_exact_control_and_extension(self):
        runner.check_matrix(sample(False), 1, False)
        runner.check_matrix(sample(True), 0, True)
        for extended, bad_exit in ((False, 0), (False, 2), (True, 1), (True, -9)):
            with self.subTest(extended=extended, code=bad_exit), self.assertRaises(ValueError):
                runner.check_matrix(sample(extended), bad_exit, extended)

    def test_no_generic_failure_or_different_gap(self):
        for key, val in (("missing", []), ("missing", ["inline/solve_vram_plan"]),
                         ("extension", sample(True)["extension"]), ("variant_rows_per_build", 0)):
            with self.subTest(key=key), self.assertRaises(ValueError):
                runner.check_matrix(sample(False) | {key: val}, 1, False)
        for key in ["minimal", runner.LIVE]:
            for field, replacement in [("reason", "timeout in checked_div"), ("path", "different function")]:
                control = sample(False)
                control["baseline"][key][2][0][field] = replacement
                with self.subTest(field=field, key=key), self.assertRaises(ValueError):
                    runner.check_matrix(control, 1, False)

    def test_no_replacement_units_or_weaker_claims(self):
        for extended in [False, True]:
            base = sample(extended)
            for key in base["proofs"]:
                s = copy.deepcopy(base)
                s["proofs"]["guarded/solve_vram_plan"] = s["proofs"].pop(key)
                with self.subTest(key=key), self.assertRaises(ValueError):
                    runner.check_matrix(s, 0 if extended else 1, extended)
        for key, val in [("status", "proof_failed"), ("kernels", []), ("theorem", "BodyStaticAdmittedV2")]:
            s = sample(True)
            s["proofs"][runner.LIVE][key] = val
            with self.assertRaises(ValueError):
                runner.check_matrix(s, 0, True)

    def test_no_model_or_mutation_drift(self):
        for field, key, val in [("extension", "model", runner.PIN_MODEL), ("extension", "patch", "other"),
                                ("extension", "extension", setup.ANNEAL), ("negative", "none", "timeout"),
                                ("additional", "restored", False), ("bridges", "live", {"original": ""})]:
            s = sample(True)
            s[field][key] = val
            with self.subTest(key=key), self.assertRaises(ValueError):
                runner.check_matrix(s, 0, True)


class SetupTests(unittest.TestCase):
    def test_leanrein_module_must_match_both_go_sums(self):
        module = "modernc.org/sqlite"
        version = "v1.64.0"
        sums = {f"{module} {version} h1:source", f"{module} {version}/go.mod h1:metadata"}
        info = {"Path": module, "Version": version, "Sum": "h1:source", "GoModSum": "h1:metadata"}
        setup.check_module(info, module, version, sums)
        for field in info:
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "go.sum"):
                setup.check_module(info | {field: "changed"}, module, version, sums)
        with self.assertRaisesRegex(ValueError, "go.sum"):
            setup.check_module(info, module, version, set())

    def test_changed_gitlab_tag_stops_before_packaging(self):
        with tempfile.TemporaryDirectory() as tmp:
            cache = Path(tmp)
            (cache / "go/src/cmd/vendor/golang.org/x/mod").mkdir(parents=True)
            (cache / "LeanRein").mkdir()
            (cache / "LeanRein/go.sum").touch()
            with patch.object(setup, "run") as run, patch.object(setup, "git", return_value="other"):
                with self.assertRaisesRegex(ValueError, "changed checkout"):
                    setup.stage_leanrein_modules(cache, {})
                self.assertEqual([args.args[1] for args in run.call_args_list], ["go", "git"])

    def test_check_both_archives_before_extraction(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(archives, "DATA", Path(tmp)):
            saved, work = Path(tmp), Path(tmp) / "work"
            work.mkdir()
            first = saved / "issue16-19-evidence.tar.zst"
            last = saved / "issue20-evidence.tar.zst"
            first.write_bytes(b"first")
            last.write_bytes(b"last")
            (saved / "evidence.sha256").write_text(
                f"{setup.digest(first)}  {first.name}\n{setup.digest(last)}  {last.name}\n")
            last.write_bytes(b"corrupt")
            with patch.object(archives, "run") as run:
                with self.assertRaisesRegex(ValueError, "archive digest mismatch"):
                    archives.unpack(saved, work)
                run.assert_not_called()

    def test_reference_outputs(self):
        counts = {key: len(files) for key, files in runner.read(runner.DATA / "expected.json").items()}
        self.assertEqual(counts, {"16": 10, "17": 19, "18": 19, "19": 11, "20": 32, "20-extended": 6})
        with tempfile.TemporaryDirectory() as tmp, patch.object(runner, "DATA", Path(tmp)):
            file = Path(tmp) / "Proof.lean"
            file.write_text("original")
            (Path(tmp) / "expected.json").write_text(json.dumps({"20": {file.name: setup.digest(file)}}))
            self.assertEqual(runner.check_reference("20", Path(tmp)), 1)
            file.write_text("changed")
            with self.assertRaisesRegex(ValueError, "historical output changed"):
                runner.check_reference("20", Path(tmp))
            file.unlink()
            with self.assertRaises(FileNotFoundError):
                runner.check_reference("20", Path(tmp))

    def test_unprepared_or_changed_cache(self):
        with tempfile.TemporaryDirectory() as tmp:
            cache = Path(tmp)
            with self.assertRaisesRegex(ValueError, "setup_codex_cloud"):
                setup.ready(cache)
            (cache / "ready.json").write_text('{"tools": {"lean": "built"}}')
            with patch.object(setup, "validate", return_value={"tools": {"lean": "different"}}):
                with self.assertRaisesRegex(ValueError, "setup inputs changed"):
                    setup.ready(cache)

    def test_patch_and_original_commit(self):
        self.assertEqual(setup.digest(setup.check_patch()), setup.PATCH)
        raw = (setup.DATA / "anneal.commit").read_bytes()
        self.assertEqual(hashlib.sha1(f"commit {len(raw)}\0".encode() + raw).hexdigest(), setup.EXT)
        self.assertEqual(raw.splitlines()[1].decode(), "parent " + setup.ANNEAL)

    def test_patch_and_download_tampering(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(setup, "DATA", Path(tmp)):
            (Path(tmp) / "checked-div.patch").write_text("changed")
            with self.assertRaises(ValueError):
                setup.check_patch()
            (Path(tmp) / "archive").write_text("corrupt")
            with self.assertRaises(ValueError):
                setup.fetch(Path(tmp), "0" * 64 + "  https://example.invalid/archive")

    def test_control_ignores_inherited_extension(self):
        with patch.dict("os.environ", {"VRAM_ANNEAL_EXTENSION": "/other", "VRAM_ANNEAL_BIN": "/other",
                                       "LEAN_PATH": "/other", "RUSTFLAGS": "-Copt-level=3"}):
            env = setup.environment(Path("/cache"), 2, bootstrap=Path("/rust"))
        self.assertTrue({"VRAM_ANNEAL_EXTENSION", "VRAM_ANNEAL_BIN", "LEAN_PATH", "RUSTFLAGS"}.isdisjoint(env))


if __name__ == "__main__":
    unittest.main()
