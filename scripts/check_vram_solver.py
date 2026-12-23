"""Model alignment and direct native comparisons of the division helper."""

import argparse
import json
import os
import shutil
from itertools import product
from pathlib import Path

from check_roundtrip import FOUNDATION, require, run, sha
from check_vram import REV
from vram_proof import UNITS, template


def write_solver(out):
    layer = next(line for line in template("LayerSpec").splitlines() if line.startswith("def layers "))
    source = template("Solver").replace("-- LAYERS", layer)
    (out / "Solver.lean").write_text(source)


def model(repo, out):
    env = dict(os.environ, LEAN_PATH=str(out))
    for module in (
        "Axioms",
        "Proofs/VramAdmission",
        "Generated/VramAdmissionRustModel",
        "Proofs/VramAdmissionRefinement",
    ):
        file = Path("LeanSonic") / (module + ".lean")
        (out / file).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(repo / "spec" / file, out / file)
        (out / file.with_suffix(".log")).write_text(
            run(out, "lean", "-o", file.with_suffix(".olean"), file, env=env)
        )
    write_solver(out)
    log = run(out, "lean", "Solver.lean", env=env)
    (out / "solver.log").write_text(log)
    theorems = {}
    for name in ("option_exact", "guarded_exact", "maximal", "all_fields", "admitted_bound"):
        marker = f"'GeneratedSolver.{name}' depends on axioms: ["
        require(log.count(marker) == 1, log)
        axioms = log.split(marker)[1].split("]")[0].split(", ")
        require(set(axioms) <= FOUNDATION, log)
        theorems[name] = axioms
    return theorems


def compiler_mir(repo, out):
    # This is rustc text for diagnosis, outside the Anneal capture boundary.
    version = run(out, "rustc", "-Vv")
    require("f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1" in version, "rustc drift")
    (out / "rustc.log").write_text(version)
    modules = ["generated_spec", "generated_sku_portability", "vram_admission"]
    for side in ("live", "guarded"):
        work = out / side
        work.mkdir()
        (work / "lib.rs").write_text(" ".join(f"pub mod {name};" for name in modules) + "\n")
        for name in modules:
            shutil.copy(repo / "crates/leansonic-core/src" / (name + ".rs"), work)
        if side == "guarded":
            target = work / "vram_admission.rs"
            text = target.read_text()
            old = (out / "original.rs").read_text()
            require(text.count(old) == 1, "unexpected helper count")
            target.write_text(text.replace(old, (out / "guarded.rs").read_text().rstrip()))
        run(
            work,
            "rustc",
            "--edition=2024",
            "--crate-type=lib",
            "--crate-name=roundtrip",
            "-Coverflow-checks=no",
            "-Cdebug-assertions=no",
            "--emit=mir",
            "lib.rs",
        )
        mir = (work / "roundtrip.mir").read_text()
        require(mir.count("\nfn solve_vram_plan(") == 1, "ambiguous solver")
        start = mir.index("fn solve_vram_plan(")
        solver = mir[start : mir.index("\n}", start) + 2] + "\n"
        require("max_fit_layers(" in solver, "missing call")
        (work / "solver.mir").write_text(solver)
        helper = mir[mir.index("fn max_fit_layers(") : start]
        require(("::checked_div(" in helper) == (side == "live"), "division site drift")
    digest = sha(out / "live/solver.mir")
    require(sha(out / "guarded/solver.mir") == digest, "solver body changed")
    return digest


def bridge(source, out, folder, artifacts=None):
    """Check solver alignment, linking the original unit theorem when supplied."""
    pin = Path(shutil.which("rustc")).parents[2]
    for src in (source / "LeanSonic").rglob("*.lean"):
        dest = out / src.relative_to(source)
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(src, dest)
    write_solver(out)
    library = artifacts / "lean-lib" if artifacts else pin / "share/anneal/prebuilt/lib"
    env = dict(os.environ, LEAN_PATH=f"{out}:{library}")
    lean = pin / "lean/bin/lean"

    def compile_module(module):
        src = out / (module + ".lean")
        log = run(out, lean, "-M12288", "-o", module + ".olean", module + ".lean", env=env)
        src.with_suffix(".log").write_text(log)
        return log

    def audit(log, name):
        marker = f"'Bridge.{name}' depends on axioms: ["
        require(log.count(marker) == 1 and
                set(log.split(marker)[1].split("]")[0].split(", ")) <= FOUNDATION, log)

    # Keep 4.35 objects apart from the model's standalone 4.36 run.
    for name in ("Spec", "Bridge"):
        shutil.copy(UNITS / folder / (name + ".lean"), out)
    for module in ("LeanSonic/Axioms", "LeanSonic/Proofs/VramAdmission",
                   "LeanSonic/Generated/VramAdmissionRustModel",
                   "LeanSonic/Proofs/VramAdmissionRefinement", "Solver", "Spec"):
        compile_module(module)
    audit(compile_module("Bridge"), "align")
    result = {"spec": sha(out / "Spec.lean"), "alignment": sha(out / "Bridge.lean")}
    if artifacts:
        require(result["spec"] == sha(artifacts / "authored/Spec.lean"), "different solver spec")
    if folder == "live" and artifacts:
        # This client consequence is outside the receipt. Use its exact proof and MIR.
        for path in ("capture/Captured.lean", "generated/Expected.lean", "authored/Proof.lean"):
            shutil.copy(artifacts / path, out)
            compile_module(Path(path).stem)
        shutil.copy(UNITS / folder / "Client.lean", out)
        audit(compile_module("Client"), "original")
        result["original"] = sha(out / "Client.lean")
    return result


def compare(repo, out):
    src = (repo / "crates/leansonic-core/src/vram_admission.rs").read_text()
    start = src.index("const fn max_fit_layers(")
    original = src[start : src.index("\n}", start) + 2]
    guarded = (UNITS / "guarded.rs.in").read_text()
    for name, code in (("original", original), ("guarded", guarded)):
        (out / (name + ".rs")).write_text(code)
    # Import 2 private functions verbatim and exercise them in their own modules.
    (out / "probe.rs").write_text("""
macro_rules! variant {
    ($name:ident, $file:literal) => {
        mod $name {
            include!($file);
            pub fn run(n:usize,p:usize,a:usize)->usize { max_fit_layers(n,p,a) }
        }
    }
}
variant!(original, "original.rs");
variant!(guarded, "guarded.rs");
fn main() {
    use std::io::{self, BufRead};
    assert_eq!(usize::BITS, 64);
    for line in io::stdin().lock().lines() {
        let row:Vec<usize> = line.unwrap().split_whitespace().map(|v| v.parse().unwrap()).collect();
        let [n,p,a,k] = row[..] else { panic!() };
        assert_eq!(original::run(n,p,a),k);
        assert_eq!(guarded::run(n,p,a),k);
    }
}
""")
    top = 2**64 - 1
    values = sorted(
        {0, 1, 2, 3, 4, 24, top - 1, top}
        | {2**i + j for i in (8, 16, 31, 32, 48, 63) for j in (-1, 0, 1)}
    )
    rows = []
    for n, p in product(values, repeat=2):
        candidates = set(values) | {k * p + j for k in (n - 1, n, n + 1) for j in (-1, 0, 1)}
        for a in sorted(candidates):
            if 0 <= a <= top:
                k = min(n, a // p) if p else n
                require(k * p <= a and (k == n or (k + 1) * p > a), "non-maximal layer count")
                rows.append(f"{n} {p} {a} {k}\n")
    data = "".join(rows)
    (out / "inputs.txt").write_text(data)
    run(out, "rustc", "--edition=2024", "-Coverflow-checks=no", "-Cdebug-assertions=no", "probe.rs")
    run(out, "./probe", data=data)
    return len(rows)


def certify_sample(out):
    """Replay equally spaced rows from the native helper comparison."""
    from layer_certificate import replay
    from requirement_data import encoded, read_json, write_new

    rows = (out / "inputs.txt").read_text().splitlines()
    formulas, proofs = [], []
    count = min(64, len(rows))
    for i in range(count):
        n, p, a, k = map(int, rows[i * (len(rows) - 1) // max(1, count - 1)].split())
        formulas.append(dict(minimum=0, layers=n, price=p, available=a))
        proofs.append({"maximum": k})
    path = out / "sample.pbcert.json"
    write_new(out / "formulas.json", encoded(formulas))
    write_new(path, encoded(proofs))
    return replay(formulas, read_json(path))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("repo", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--certify-layers", action="store_true")
    a = parser.parse_args()
    repo, out = a.repo.resolve(), a.out.resolve()
    require(
        run(repo, "git", "rev-parse", "HEAD").strip() == REV
        and not run(repo, "git", "status", "--porcelain"),
        "need clean pinned LeanSonic",
    )
    out.mkdir()
    result = {
        "scope": "Lean models, helper execution and rustc text only",
        "theorems": model(repo, out),
        "rows": compare(repo, out),
    }
    if a.certify_layers:
        result["layer_certificate_sample"] = certify_sample(out)
    result["rustc_solver_body_sha256"] = compiler_mir(repo, out)
    result["inline_spec"] = bridge(out, out / "bridge", "solver")
    (out / "summary.json").write_text(json.dumps(result, indent=2) + "\n")
    with (out / "SHA256SUMS").open("x") as log:
        for file in sorted(out.rglob("*")):
            if file.is_file() and file.name != "SHA256SUMS":
                print(sha(file), " ", file.relative_to(out), sep="", file=log)
    print(result, sha(out / "SHA256SUMS"))


if __name__ == "__main__":
    main()
