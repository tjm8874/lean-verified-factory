"""Run pinned Anneal V2 proofs without replacing the #20 baseline."""

import argparse
import json
import os
import shutil
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from check_roundtrip import anneal, require, run, sha, write_request
from check_vram import EX, capture, native, prepare, replay
from vram_boundaries import boundaries
from vram_proof import UNITS, planner, single

BUDGET = "effective_memory_budget"
FITS = "memory_plan_fits"
SOLVER = "solve_vram_plan"
LAYERS = "max_fit_layers"
OPS = ("saturating_sub", "saturating_add", "saturating_mul")
REQUIRED = {f"{side}/{fn}" for side in ("inline", "live") for fn in (BUDGET, FITS, SOLVER)}


# Keep the expected proof set independent of the verification schedule.
EXPECTED = {
    "inline/solve_vram_plan",
    "inline/effective_memory_budget",
    "inline/memory_plan_fits",
    "live/effective_memory_budget",
    "live/memory_plan_fits",
    "guarded/max_fit_layers",
    "saturating_sub/saturating_sub",
    "saturating_mul/saturating_mul",
    "saturating_add/saturating_add",
}


def missing_units(captures, proofs):
    verified = {
        key
        for key, value in proofs.items()
        if value["status"] == "selected_unit_verified"
        and value["theorem"] == "Trusted.MirSemantics.UnitTheoremV2"
        and "con-ron" in value["kernels"]
        and captures.get(key) == "typed"
    }
    require(EXPECTED <= verified, "missing V2 evidence: " + str(sorted(EXPECTED - verified)))
    return sorted(REQUIRED - verified)


def variants(out):
    # Use a separate generated template. The original adapter remains reproducible.
    inline = out / "inline"
    inline.mkdir()
    for name in ("lib.rs", "Rules.lean", "Rules.olean", "Emit.lean"):
        shutil.copy(out / "gen" / name, inline)
    src = (EX / "planner.rs.in").read_text()
    template = (
        src[: src.index("pub fn effective")]
        + (UNITS / "inline.rs.in").read_text()
        + src[src.index("pub enum Result") :]
    )
    (inline / "planner.rs.in").write_text(template)
    run(inline, "lean", "--run", inline / "Emit.lean", env=dict(os.environ, LEAN_PATH=str(inline)))
    guarded = out / "guarded"
    guarded.mkdir()
    for f in (out / "live").glob("*.rs"):
        shutil.copy(f, guarded)
    target = guarded / "vram_admission.rs"
    src = target.read_text()
    start = src.index("const fn max_fit_layers")
    end = src.index("\n}", start) + 2
    target.write_text(src[:start] + (UNITS / "guarded.rs.in").read_text().rstrip() + src[end:])
    for op in OPS:
        unit = out / op
        unit.mkdir()
        (unit / "lib.rs").write_text(f"pub fn {op}(a:usize,b:usize)->usize {{ a.{op}(b) }}\n")
    data = (out / "inputs.txt").read_text()
    expected = (out / "lean.txt").read_text().splitlines()
    for folder in (inline, guarded):
        require(native(folder, data, folder == inline) == expected, folder.name + " mismatch")
    return len(expected)


def stage(out, side, fn):
    src = out / side
    unit = out / "units" / side / fn
    unit.mkdir(parents=True)
    files = sorted(f.name for f in src.glob("*.rs"))
    for file in files:
        shutil.copy(src / file, unit)
    root = "generated.rs" if side == "inline" else "lib.rs"
    selected = "vram_admission::" + fn if side in ("live", "guarded") else fn
    write_request(unit, selected, root, files)
    status = capture(unit, root, files, selected)
    require(status[0] == 0, str(status))
    pin = Path(shutil.which("rustc")).parents[2]
    path = unit / fn
    (path / "typecheck.log").write_text(
        run(
            path,
            pin / "lean/bin/lean",
            "Captured.lean",
            env=dict(os.environ, LEAN_PATH=str(pin / "share/anneal/prebuilt/lib")),
        )
    )
    manifest = json.loads((path / "capture.json").read_text())
    require(
        manifest["compiler"]["commit"] == "f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1"
        and [e["path"] for e in manifest["selected"]] == [selected],
        "compiler or selection drift",
    )
    if fn == SOLVER:
        # Check every captured body, without confusing static admission with a run.
        env = dict(os.environ, LEAN_PATH=f"{path}:{pin}/share/anneal/prebuilt/lib")
        run(path, pin / "lean/bin/lean", "-o", "Captured.olean", "Captured.lean", env=env)
        bodies = manifest["program"]["bodies"]
        require(bodies and manifest["program"]["mir_profile_version"] == 2, "solver profile drift")
        source = """import Trusted.MirSemantics
import Captured
open Trusted.MirSemantics Captured
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
"""
        source += "".join(
            f"example : BodyStaticAdmittedV2 program body_{i} = true := by decide\n"
            for i in range(len(bodies))
        )
        (path / "Admission.lean").write_text(source)
        (path / "admission.log").write_text(run(path, pin / "lean/bin/lean", "Admission.lean", env=env))
        if side == "inline":
            for module in ("Spec.lean", "Proof.lean"):
                shutil.copy(UNITS / "solver" / module, unit)
    elif fn in (BUDGET, FITS):
        body = manifest["program"]["bodies"][0]
        planner(unit, body, side == "inline", fn == FITS)
    else:
        single(unit, fn)
    return unit, selected, files


def verify(job):
    unit, selected, files = job
    r = anneal(unit, Path(os.environ["ANNEAL_DIR"]), selected, v2_sources=files)
    fn = unit.name
    require(
        sha(unit / fn / "Captured.lean") == sha(unit / "mir/capture/Captured.lean"), "different capture"
    )
    return {
        "status": r["status"],
        "theorem": r["audit"]["canonicalRoot"],
        "axioms": r["audit"]["axioms"],
        "kernels": r["audit"]["kernelsPassed"],
        "receipt": sha(unit / "anneal.json"),
    }


def mutant(out, fn, change):
    unit = out / "negative" / change
    unit.mkdir(parents=True)
    clean = out / "units/live" / fn
    for f in [*clean.glob("*.rs"), clean / "request.json", clean / "Spec.lean", clean / "Proof.lean"]:
        shutil.copy(f, unit)
    shutil.copy(out / change / "mutated.txt", unit / "vram_admission.rs")
    p = subprocess.run(
        [
            "cargo",
            "run",
            "--locked",
            "-p",
            "cargo-anneal",
            "--",
            "verify",
            "--request",
            unit / "request.json",
            "--receipt-out",
            unit / "anneal.json",
            "--artifacts",
            unit / "mir",
        ],
        cwd=os.environ["ANNEAL_DIR"],
        check=False,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    (unit / "anneal.log").write_text(p.stdout)
    r = json.loads((unit / "anneal.json").read_text())
    require(
        p.returncode == 1
        and r["status"] == "proof_failed"
        and r["phase"] == "audit"
        and "Proof.lean" in r["detail"]
        and "heartbeat" not in r["detail"].lower()
        and "timeout" not in r["detail"].lower()
        and (unit / "mir/capture/Captured.lean").exists(),
        change,
    )
    return r["status"]


def main():
    p = argparse.ArgumentParser()
    p.add_argument("repo", type=Path)
    p.add_argument("out", type=Path)
    p.add_argument("--strict", action="store_true", help="also require both unchanged solver units")
    p.add_argument("--jobs", type=int, default=3)
    a = p.parse_args()
    out = a.out.resolve()
    out.mkdir()
    for name in ("snapshot.json", "probe.rs"):
        shutil.copy(EX / name, out)
    baseline = prepare(out, a.repo.resolve())
    execution = replay(out)
    rows = variants(out)
    additional = boundaries(out)
    jobs = {}
    captures = {}
    for side, functions in [
        ("inline", [BUDGET, FITS, SOLVER]),
        ("live", [BUDGET, FITS]),
        ("guarded", [LAYERS, SOLVER]),
        *((op, [op]) for op in OPS),
    ]:
        for fn in functions:
            key = side + "/" + fn
            job = stage(out, side, fn)
            captures[key] = "typed"
            if fn != SOLVER or side == "inline":
                jobs[key] = job
    captures["live/" + SOLVER] = baseline["live/" + SOLVER][1]
    require(
        captures["live/" + SOLVER] == "unsupported"
        and captures["inline/" + SOLVER] == "typed"
        and captures["guarded/" + SOLVER] == "typed",
        "solver capture scope changed",
    )
    with ThreadPoolExecutor(max_workers=a.jobs) as pool:
        proofs = dict(zip(jobs, pool.map(verify, jobs.values()), strict=True))
        negatives = dict(
            zip(
                ("double", "equal"),
                pool.map(lambda pair: mutant(out, *pair), [(BUDGET, "double"), (FITS, "equal")]),
                strict=True,
            )
        )
    missing = missing_units(captures, proofs)
    result = {
        "scope": "partial: generated solver verified, live solver missing",
        "baseline": baseline,
        "captures": captures,
        "proofs": proofs,
        "missing": missing,
        "static_admission": ["inline/" + SOLVER, "guarded/" + SOLVER],
        "execution": execution,
        "variant_rows_per_build": rows,
        "additional": additional,
        "negative": negatives,
    }
    (out / "summary.json").write_text(json.dumps(result, indent=2) + "\n")
    with (out / "SHA256SUMS").open("x") as log:
        for file in sorted(out.rglob("*")):
            if file.is_file() and file.name != "SHA256SUMS":
                print(sha(file), " ", file.relative_to(out), sep="", file=log)
    print(missing, sha(out / "SHA256SUMS"))
    if a.strict and missing:
        raise SystemExit("missing solver receipts")


if __name__ == "__main__":
    main()
