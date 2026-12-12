"""Compare pinned solver captures with one explicitly declared external helper.

This diagnostic never issues an Anneal receipt or supplies a stub to verify.
"""

import argparse
import json
import os
import shutil
from pathlib import Path

from check_roundtrip import FOUNDATION, require, run, sha
from check_vram import REV, capture
from vram_proof import UNITS, single, template

SOLVER = "vram_admission::solve_vram_plan"
HELPER = "vram_admission::max_fit_layers"


def collect(repo, out, pin):
    modules = ["generated_spec", "generated_sku_portability", "vram_admission"]
    live = out / "live"
    live.mkdir()
    (live / "lib.rs").write_text(" ".join(f"pub mod {name};" for name in modules) + "\n")
    for name in modules:
        shutil.copy(repo / "crates/leansonic-core/src" / (name + ".rs"), live)
    files = sorted(f.name for f in live.glob("*.rs"))
    guarded = out / "guarded"
    shutil.copytree(live, guarded)
    f = guarded / "vram_admission.rs"
    src = f.read_text()
    start = src.index("const fn max_fit_layers")
    end = src.index("\n}", start) + 2
    require("avail.checked_div(bytes_per_layer)" in src[start:end], "unexpected original helper")
    f.write_text(src[:start] + (UNITS / "guarded.rs.in").read_text().rstrip() + src[end:])
    outcome = capture(live, "lib.rs", files, SOLVER)
    require(
        outcome[:2] == [1, "unsupported"] and "checked_div" in str(outcome[2]), "review capture support"
    )
    cmd = [
        pin / "bin/anneal-rustc-capture",
        "capture",
        "--crate-root",
        live / "lib.rs",
        "--crate-name",
        "roundtrip",
        "--target",
        "x86_64-unknown-linux-gnu",
        "--source-root",
        live,
        "--select",
        SOLVER,
        "--assume-stub",
        HELPER,
        "--out-dir",
        live / "stub",
    ]
    for file in files:
        cmd.extend(["--source-file", live / file])
    (live / "stub.log").write_text(run(live, *cmd))
    for fn in (SOLVER, HELPER):
        require(capture(guarded, "lib.rs", files, fn)[0] == 0, fn)
    return live / "stub", guarded / "solve_vram_plan", guarded / "max_fit_layers"


def compare(stub, guarded, helper):
    a, b, c = [json.loads((path / "capture.json").read_text()) for path in (stub, guarded, helper)]
    require(a["configuration"].pop("assumed_stubs") == [HELPER], "unexpected assumption")
    require(
        a["configuration"] == b["configuration"] == c["configuration"]
        and a["compiler"] == b["compiler"] == c["compiler"]
        and a["compiler"]["commit"] == "f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1",
        "capture drift",
    )
    x, y, z = [m["program"]["bodies"] for m in (a, b, c)]
    require(
        len(x) == len(y) == 6 and len(z) == 1 and x[:5] == y[:5] and y[5] == z[0],
        "different solver bodies",
    )
    require(
        x[5].get("is_external")
        and not x[5]["blocks"]
        and x[5]["identity"] == z[0]["identity"] == "rust-path-v1::" + HELPER
        and z[0]["blocks"]
        and not z[0].get("is_external"),
        "unexpected helper",
    )
    return [i["identity"] for i in x[:5]]


def lean_check(out, pin, paths):
    lean = pin / "lean/bin/lean"
    env = dict(os.environ, LEAN_PATH=f"{out}:{pin}/share/anneal/prebuilt/lib")

    def compile_module(name):
        return run(out, lean, "-o", name + ".olean", name + ".lean", env=env)

    for path, name in zip(paths, ["Stub", "Captured", "Helper"], strict=True):
        src = (path / "Captured.lean").read_text()
        require(src.count("Captured") == 2, "unexpected generated namespaces")
        (out / (name + ".lean")).write_text(src.replace("Captured", name))
        compile_module(name)
    # Recheck the isolated helper's proof at its actual index in the solver program.
    single(out, "max_fit_layers")
    spec = (out / "Spec.lean").read_text().split("def specs")[0]
    (out / "Spec.lean").write_text(
        spec.replace("entryProgForBody p 0", "entryProgForBody p 5") + "end Spec\n"
    )
    compile_module("Spec")
    proof = (out / "Proof.lean").read_text().split("theorem verify")[0]
    proof = (
        proof.replace("import Expected", "import Captured\nimport Spec")
        .replace("body_0", "body_5")
        .replace("entryProgForBody program 0", "entryProgForBody program 5")
        .replace("⟨program,0,", "⟨program,5,")
        .replace("frameV2 0 0 0", "frameV2 5 0 0")
    )
    (out / "Proof.lean").write_text(proof + "#print axioms correct\nend Proof\n")
    (out / "Link.lean").write_text(template("Link"))
    (out / "Call.lean").write_text(template("Call"))
    log = compile_module("Proof") + compile_module("Link") + compile_module("Call")
    (out / "audit.log").write_text(log)
    for name in ("Proof.correct", "replacement", "signature", "linked_correct", "layer_call"):
        marker = f"'{name}' depends on axioms: ["
        require(log.count(marker) == 1, log)
        require(set(log.split(marker)[1].split("]")[0].split(", ")) <= FOUNDATION, log)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("repo", type=Path)
    p.add_argument("out", type=Path)
    args = p.parse_args()
    repo, out = args.repo.resolve(), args.out.resolve()
    require(
        run(repo, "git", "rev-parse", "HEAD").strip() == REV
        and not run(repo, "git", "status", "--porcelain"),
        "need clean pinned LeanSonic",
    )
    out.mkdir()
    pin = Path(shutil.which("rustc")).parents[2]
    paths = collect(repo, out, pin)
    same = compare(*paths)
    lean_check(out, pin, paths)
    result = {
        "scope": "structural replacement, helper entry and guarded call from block 18 to block 19",
        "external_in_live_capture": HELPER,
        "identical_bodies": same,
        "solver_verified": False,
    }
    (out / "summary.json").write_text(json.dumps(result, indent=2) + "\n")
    with (out / "SHA256SUMS").open("x") as log:
        for file in sorted(out.rglob("*")):
            if file.is_file() and file.name != "SHA256SUMS":
                print(sha(file), " ", file.relative_to(out), sep="", file=log)
    print(result, sha(out / "SHA256SUMS"))


if __name__ == "__main__":
    main()
