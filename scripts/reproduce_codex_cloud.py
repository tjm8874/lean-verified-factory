"""Rebuild selected #16–#20 results offline from the staged, revision-pinned sources."""

import argparse
import json
from pathlib import Path
import shutil
import subprocess

from check_roundtrip import FEATURES, check_receipt, require
from check_vram_units import EXPECTED, SOLVER, check_regression, check_solver_capture, missing_units
from setup_codex_cloud import (CACHE, DATA, EXT, LEAVES, LIB, MODEL, PATCH, REIN, REVISIONS,
                               digest, environment, ready, toolchain)
from vram_extension import evidence

LIVE = "live/" + SOLVER
PIN_MODEL = "d1ffb7c11c7a6a9413f5fa67be866e536ecdac7cce1cc70c998bd0ff9d10a14d"
OK = "selected_unit_verified"


def read(path):
    return json.loads(path.read_text())


def check_reference(key, directory):
    """Compare deterministic outputs, never use an archived receipt to satisfy a proof."""
    expected = read(DATA / "expected.json")[key]
    require(expected, "empty set of reference outputs")
    for name, sha in expected.items():
        require(digest(directory / name) == sha, f"historical output changed: {key}/{name}")
    return len(expected)


def verify_report(directory):
    report = read(directory / "summary.json")
    require(report["sha256"], "empty file list")
    for name, sha in report["sha256"].items():
        require(digest(directory / name) == sha, f"changed artifact {directory / name}")
    return report


def check_matrix(result, code, extended):
    """The expected nonzero exit is meaningful only with complete positive evidence."""
    expected = EXPECTED | {LIVE} if extended else EXPECTED
    missing = [] if extended else [LIVE]
    require(code == (0 if extended else 1), "wrong strict exit")
    require(len(expected) == (10 if extended else 9) and set(result["proofs"]) == expected,
            "wrong set of selected units")
    require(result["missing"] == missing_units(result["captures"], result["proofs"]) == missing,
            "unexpected missing units")
    require(result["captures"][LIVE] == ("typed" if extended else "unsupported"), "wrong live capture")
    for key, path in (("minimal", "checked"), (LIVE, "vram_admission::max_fit_layers")):
        failure = result["baseline"][key]
        require(failure[:2] == [1, "unsupported"] and len(failure[2]) == 1
                and failure[2][0]["path"] == path and failure[2][0]["reason"] ==
                "bb0 terminator: unsupported core call `core::num::<impl usize>::checked_div`",
                "missing checked_div control")
    changes = {"equal", "double"}
    if extended:
        changes.update(("resident", "none", "full"))
        identity = result["extension"]
        require(identity["extension"] == EXT and identity["model"] == MODEL and identity["patch"] == PATCH,
                "wrong trusted extension")
        require(set(result["bridges"]) == {"live", "inline"} and result["bridges"]["live"]["original"],
                "missing original solver theorem")
    else:
        require(result["extension"] is None and result["bridges"] == {}, "extension in pinned run")
    require(result["negative"] == dict.fromkeys(changes, "proof_failed"), "incomplete mutation audit")
    check_regression(result["variant_rows_per_build"], result["execution"])
    extra = result["additional"]
    require(extra["rows"] == 12 and extra["restored"] and len(extra["none_to_zero"]) == 1
            and len(extra["full_strict"]) == 3, "extra boundary coverage changed")


def compare_units(pinned, extended):
    for key in sorted(EXPECTED):
        for name in ("Spec.lean", "Proof.lean", "mir/capture/Captured.lean"):
            rel = Path("units") / key / name
            require(digest(pinned / rel) == digest(extended / rel), f"cross-build drift {rel}")
    for name in ("inputs.txt", "lean.txt", "snapshot.json", "boundaries/lean.txt"):
        require(digest(pinned / name) == digest(extended / name), f"replay drift {name}")


class Reproduction:
    def __init__(self, cache, out, jobs):
        self.cache, self.out, self.jobs = cache, out, jobs
        self.env = environment(cache, jobs)
        self.env.update(GOPROXY="off", CARGO_NET_OFFLINE="true")
        self.lib = cache / LIB
        self.pin = cache / "anneal"
        self.report = {"setup": ready(cache), "stages": {}, "commands": {},
                       "reference_manifest": digest(DATA / "expected.json")}

    def execute(self, log, cwd, *cmd, expected=0, **overrides):
        path = self.out / (log + ".log")
        print(f"Running {log}", flush=True)
        with path.open("x") as stream:
            result = subprocess.run(cmd, cwd=cwd, env=self.env | overrides, stdout=stream,
                                    stderr=subprocess.STDOUT)
        self.report["commands"][log] = {"exit": result.returncode, "log": path.name,
                                         "sha256": digest(path)}
        if result.returncode != expected:
            raise RuntimeError(f"{log} exited {result.returncode}, see {path}\n{path.read_text()[-1600:]}")
        return result.returncode

    def source(self, issue):
        dest = self.out / str(issue)
        dest.mkdir()
        tar = dest / "source.tar"
        self.execute(f"{issue}-source", self.cache / "Factory", "git", "archive",
                     "--output", tar, LEAVES if issue == "leaves" else REVISIONS[issue])
        src = dest / "source"
        src.mkdir()
        self.execute(f"{issue}-extract", src, "tar", "-xf", tar)
        return src

    def early(self, issue):
        src = self.source(issue)
        out = src.parent
        script = ["python3", "scripts/check_roundtrip.py" if issue < 18 else
                  "scripts/check_reservation.py", "--go-lib", self.lib]
        local = ["--local"] if issue < 18 else ["--negative"]
        linux = ["--anneal", self.pin] if issue < 18 else ["--anneal"]
        if issue < 18:
            self.execute(f"{issue}-tests", src, "python3", "-m", "unittest", "discover",
                         "-s", "tests", "-p", "test_roundtrip.py")
        for step, flags in [("local", local), ("linux", linux), ("restored", linux)]:
            if step == "restored":
                if issue == 16:
                    self.mutate_emitters(src)
                elif issue == 17:
                    self.execute("17-negative", src, "python3", "scripts/mutate_roundtrip.py",
                                 out / "linux", out / "negative")
                else:
                    self.mutate_reservation(out)
            self.execute(f"{issue}-{step}", src, *script, "--out", out / step, *flags)
            s = verify_report(out / step)
            expected = "unverified" if step == "local" else OK
            if issue == 18:
                require(s["native_each"] == 1280 and s["retry_steps_each"] == 4 and
                        s["mir"] == dict.fromkeys(("accept", "advance", "balance"), expected) and
                        s["go_exact"] == ["accept", "advance", "balance", "step_exact"], "reservation drift")
                if step == "local":
                    require({k: v[0] for k, v in s["mutations"].items()} ==
                            {"swap": 42, "auth": 28, "debit": 672, "closed": 256}, "mutation drift")
            else:
                names = ["Add", "Fits"] if issue == 16 else ["Add", "Fits", "Remaining"]
                require(s["go_exact"] == names and s["native_pairs"] == 81, "scalar coverage")
                for name in names:
                    status = "unverified" if issue == 16 and name == "Fits" else expected
                    require(s["rust_mir_" + name.lower()] == status, "scalar receipt status")
            for f in ("lib.rs", "vectors.txt", "Factory/Gen/Policy.lean"):
                require(digest(out / step / f) == digest(out / "local" / f), f"changed {f}")
        return {"revision": REVISIONS[issue], "summary": digest(out / "restored/summary.json"),
                "vectors": 1280 if issue == 18 else 81, "restored": True,
                "reference_files": check_reference(str(issue), out / "restored")}

    def mutate_emitters(self, src):
        out = src.parent
        for lang, old, new, diagnostic in [
            ("go", 'body fits ++ " }', '"x < y" ++ " }', "Policy.Fits x y"),
            ("rust", 'body total ++ " }', '"x - y" ++ " }', "rust-probe differs from the Lean oracle"),
        ]:
            copy = out / ("source-" + lang)
            shutil.copytree(src, copy)
            emit = copy / "examples/roundtrip/Emit.lean"
            lines = emit.read_text().splitlines(keepends=True)
            marker = "func Fits(" if lang == "go" else "pub fn add("
            require(sum(marker in line and old in line for line in lines) == 1, "unexpected emitter")
            emit.write_text("".join(line.replace(old, new) if marker in line else line for line in lines))
            self.execute("16-" + lang, copy, "python3", "scripts/check_roundtrip.py", "--local",
                         "--go-lib", self.lib, "--out", out / lang, expected=1)
            log = (self.out / f"16-{lang}.log").read_text()
            require(diagnostic in log and "timeout" not in log.lower(), "missing negative diagnostic")
        case = out / "mut"
        case.mkdir()
        for f in ("Proof.lean", "Spec.lean", "request.json"):
            shutil.copy(out / "linux" / f, case)
        shutil.copy(out / "rust/lib.rs", case)
        self.execute("16-mir", self.pin, "cargo", "run", "--locked", "-p", "cargo-anneal", "--",
                     "verify", "--request", case / "request.json", "--receipt-out", case / "receipt.json",
                     "--artifacts", case / "mir", expected=1)
        r = read(case / "receipt.json")
        require(r["status"] == "proof_failed" and r["phase"] == "audit" and "Proof.lean" in r["detail"]
                and "evalRvalue" in r["detail"], "missing proof failure for subtraction")

    def mutate_reservation(self, out):
        for label, old, new in [("swap", "x <= y", "y <= x"), ("auth", "&& a)", "&& true)"),
                                ("debit", "if charge", "if !charge"), ("closed", "s == 1", "s == 2")]:
            dest = out / ("go-" + label)
            dest.mkdir()
            for name in ("go.mod", "Rules.lean", "Model.lean", "Bridge.lean"):
                shutil.copy(out / "linux" / name, dest)
            shutil.copytree(out / "linux/policy", dest / "policy")
            policy = dest / "policy/policy_gen.go"
            text = policy.read_text()
            require(text.count(old) == 1, label)
            policy.write_text(text.replace(old, new))
            env = {"LEAN_PATH": f"{dest}:{self.lib}"}
            stem = "18-" + label
            self.execute(stem + "-gen", dest, "go2lean", "gen", "-lean", ".", "-root",
                         "Factory", "./policy", **env)
            for name in ("Rules", "Model", "Factory/Gen/Policy"):
                self.execute(stem + "-" + Path(name).name, dest, "lean", "-o", name + ".olean",
                             name + ".lean", **env)
            self.execute(stem, dest, "lean", "Bridge.lean", expected=1, **env)
            log = (self.out / (stem + ".log")).read_text()
            require("Tactic `rfl` failed" in log and
                    "timeout" not in log.lower(), "unexpected Go mutation result")

    def rein(self):
        src = self.source(19)
        dest = src.parent / "rein"
        self.execute("19-rein", src, "python3", "scripts/check_leanrein.py",
                     "--repo", self.cache / "LeanRein", "--go-lib", self.lib, "--out", dest)
        s = verify_report(dest)
        require(s["revision"] == REIN and s["budget_vectors"] == 1331 and
                s["authorization_vectors"] == 128, "LeanRein coverage")
        return {"revision": REVISIONS[19], "summary": digest(dest / "summary.json"),
                "budget": 1331, "authorization": 128, "restored": True,
                "reference_files": check_reference("19", dest)}

    def matrix(self, src, extended):
        label = "extended" if extended else "pinned"
        d = src.parent / label
        bins = self.cache / "ext-target/release"
        config = {"VRAM_ANNEAL_EXTENSION": str(self.cache / "extension"),
                  "VRAM_ANNEAL_BIN": str(bins)} if extended else {}
        code = self.execute("20-" + label, src, "python3", "scripts/check_vram_units.py",
                            self.cache / "LeanSonic", d, "--jobs", str(self.jobs), "--strict",
                            expected=0 if extended else 1, **config)
        self.execute("20-" + label + "-files", d, "sha256sum", "--quiet", "-c", "SHA256SUMS")
        report = read(d / "summary.json")
        check_matrix(report, code, extended)
        reference_count = check_reference("20", d)
        if extended:
            reference_count += check_reference("20-extended", d)
        capture = (bins if extended else toolchain(self.cache) / "bin") / "anneal-rustc-capture"
        capture_hash = digest(capture)
        cli = (bins if extended else self.cache / "target/debug") / "cargo-anneal"
        if extended:
            require(digest(cli) == report["extension"]["cli"] and digest(d / "checked-div.patch") == PATCH,
                    "extension CLI or patch drift")
        else:
            require((self.out / "20-pinned.log").read_text().strip().endswith("missing solver receipts"),
                    "unexpected strict failure")
        for key, proof in report["proofs"].items():
            side, name = key.split("/")
            selected = ("vram_admission::" if side in ("live", "guarded") else "") + name
            unit = d / "units" / key
            r = read(unit / "anneal.json")
            check_receipt(r, unit, selected, v2_sources=sorted(f.name for f in unit.glob("*.rs")))
            require(evidence(r, unit) == proof and r["capture_binary_sha256"] == capture_hash
                    and r["model_manifest_sha256"] == (MODEL if extended else PIN_MODEL), key)
            if name == SOLVER:
                check_solver_capture(read(unit / "mir/capture/capture.json"), side)
            self.execute(f"20-{label}-{side}-{name}", unit, cli, "inspect", unit / "anneal.json",
                         "--verify-artifacts", unit / "mir", "--require-exact-artifacts",
                         "--require-containment", "--require-untainted",
                         "--allow-anneal-unstable", ",".join(FEATURES))
        print(f"{label} {len(report['proofs'])}/10, strict exit {code}, missing={report['missing']}",
              flush=True)
        return {"strict_exit": code, "verified": len(report["proofs"]), "missing": report["missing"],
                "reference_files": reference_count,
                "manifest": digest(d / "SHA256SUMS"), "model": MODEL if extended else PIN_MODEL}

    def vram(self, suite):
        src = self.source(20)
        d = src.parent
        results = {"revision": REVISIONS[20]}
        if suite != "extended":
            results["pinned"] = self.matrix(src, False)
        if suite != "pinned":
            results["extended"] = self.matrix(src, True)
            live = d / "extended"
            self.execute("20-witness", src, toolchain(self.cache) / "lean/bin/lean", "-M8192",
                         "examples/vram/units/live/Witness.lean",
                         LEAN_PATH=f"{live}/bridges/live:{live}/units/{LIVE}/mir/lean-lib")
            self.execute("20-model", src, "python3", "scripts/check_vram_solver.py",
                         self.cache / "LeanSonic", d / "model")
            self.execute("20-model-files", d / "model", "sha256sum", "--quiet", "-c", "SHA256SUMS")
            results["layer_pairs"] = read(d / "model/summary.json")["rows"]
            require(results["layer_pairs"] == 20241, "layer comparison count")
            if "pinned" in results:
                compare_units(d / "pinned", live)
        return results

    def diagnostics(self):
        """Keep earlier partial experiments separate from the ten required V2 units."""
        d = self.out / "20"
        src = d / "source"
        sonic = self.cache / "LeanSonic"
        manifests = {}

        def experiment(name, source, script, *args):
            target = d / name
            self.execute("20-" + name, source, "python3", "scripts/" + script, *args)
            self.execute("20-" + name + "-files", target, "sha256sum", "--quiet", "-c", "SHA256SUMS")
            manifests[name] = digest(target / "SHA256SUMS")
            return read(target / "summary.json")

        leaves = experiment("leaves", self.source("leaves"), "check_vram.py", sonic, d / "leaves")
        require(leaves["proofs"] == dict.fromkeys(("room", "strict", "within"), OK)
                and leaves["captures"][LIVE][:2] == [1, "unsupported"], "leaf proof coverage")
        ops = experiment("ops", src, "check_vram_ops.py", sonic, d / "ops", "--planner")
        require({k: v["native_passed"] for k, v in ops["probes"].items()} ==
                {"checked": 4, "max_fit_layers": 63, "saturating_add": 15,
                 "saturating_mul": 15, "saturating_sub": 15}
                and len(ops["projections"]) == 4 and set(ops["negative"]) == {"equal", "double"},
                "operator probe coverage")
        link = experiment("link", src, "check_vram_link.py", sonic, d / "link")
        require(link["solver_verified"] is False and len(link["identical_bodies"]) == 5,
                "unexpected diagnostic stub claim")
        div = experiment("division", src, "check_vram_division.py", sonic, d / "pinned",
                         self.cache / "extension", self.cache / "ext-target/release",
                         d / "division", "--jobs", str(self.jobs))
        require(div["missing"] == [LIVE] and set(div["proofs"]) == EXPECTED | {"option", "live/max_fit_layers"}
                and div["model"] == MODEL and div["patch"] == PATCH and div["extension"] == EXT,
                "unexpected helper proof set")
        call = experiment("livecall", src, "check_vram_live.py", d / "division", d / "livecall")
        require(call["solver_verified"] is False and call["division"] == manifests["division"]
                and call["capture"] == digest(d / "extended/units" / LIVE / "mir/capture/Captured.lean"),
                "conditional call capture changed")
        return {"leaf_revision": LEAVES, "manifests": manifests}

    def run(self, suite, with_diagnostics=False):
        self.out.mkdir(parents=True, exist_ok=False)
        for issue in REVISIONS:
            if suite not in ("all", str(issue)) and not (issue == 20 and suite in ("extended", "pinned")):
                continue
            if issue <= 18:
                result = self.early(issue)
            elif issue == 19:
                result = self.rein()
            else:
                result = self.vram(suite)
                if with_diagnostics:
                    result["diagnostics"] = self.diagnostics()
            self.report["stages"][str(issue)] = result
            print(f"Validated #{issue}", flush=True)
        require(self.report["stages"], "empty schedule")
        ready(self.cache)
        (self.out / "report.json").write_text(json.dumps(self.report, indent=2) + "\n")
        print("Verified requested results", self.out / "report.json")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--cache", type=Path, default=CACHE)
    p.add_argument("--out", type=Path, required=True, help="a new output directory")
    p.add_argument("--jobs", type=int, choices=range(1, 5), default=2)
    p.add_argument("--suite", choices=["all", "pinned", "extended", *map(str, REVISIONS)], default="all")
    p.add_argument("--with-diagnostics", action="store_true",
                   help="also repeat the earlier partial #20 experiments (requires --suite all or 20)")
    a = p.parse_args()
    if a.with_diagnostics and a.suite not in ("all", "20"):
        p.error("--with-diagnostics requires --suite all or 20")
    Reproduction(a.cache.expanduser().resolve(), a.out.resolve(), a.jobs).run(a.suite, a.with_diagnostics)


if __name__ == "__main__":
    main()
