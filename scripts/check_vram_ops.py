"""Independent #20 probes against pinned Anneal and LeanSonic."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

from check_roundtrip import FOUNDATION, require, run, sha
from check_vram import EX, REV, capture, prepare, replay

PIN = Path(shutil.which("rustc")).parents[2]
TOP = 2**64 - 1


def projection(path, selected, proof, theorem, negative=False):
    manifest = json.loads((path / "capture.json").read_text())
    cfg = manifest["configuration"]
    require([s["path"] for s in manifest["selected"]] == [selected] and
            manifest["selected"][0]["body_index"] == 0 and
            manifest["compiler"]["commit"] == "f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1" and
            cfg["pointer_bits"] == 64 and cfg["edition"] == "2024" and
            cfg["target"] == "x86_64-unknown-linux-gnu" and
            not cfg["overflow_checks"] and not cfg["debug_assertions"], selected)
    require({s["path"]: s["sha256"] for s in manifest["source_files"]} ==
            {f.name: sha(f) for f in path.parent.glob("*.rs") if f.name != "main.rs"}, "source drift")
    lean = PIN / "lean/bin/lean"
    env = dict(os.environ, LEAN_PATH=f"{path}:{path.parents[1]}:{PIN}/share/anneal/prebuilt/lib")
    run(path, lean, "-o", "Captured.olean", "Captured.lean", env=env)
    header = """import Core
import Projection
import Captured
open Projection Projection.E Captured
set_option maxHeartbeats 4000000
"""
    (path / "Check.lean").write_text(header + proof + f"\n#check {theorem}\n")
    proc = subprocess.run([lean, "Check.lean"], cwd=path, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = proc.stdout
    (path / "proof.log").write_text(log)
    if negative:
        require(proc.returncode == 1 and "rfl" in log and "not definitionally equal" in log
                and "heartbeat" not in log, log[-1200:])
        # A changed shape alone might preserve the value. Check the native
        # counterexample on the mutant projection with the original oracle.
        witness = {
            "exact_budget": """example :
  (value program [2,2,1,0,1], value program [2,2,1,0,1] 1) = (some 0, some 0) ∧
  (budget 2 2 18446744073709551614 1 1 0 true).1 = 1 := by decide +kernel
""",
            "exact_fits": """example :
  value program [0,1,0,0,0,0,0] = some 1 ∧
  (budget 0 1 0 0 0 0 false).2.2 = false := by decide +kernel
"""}[theorem]
        (path / "Witness.lean").write_text(header + proof.split("theorem ", 1)[0] + witness)
        (path / "witness.log").write_text(run(path, lean, "Witness.lean", env=env))
        return "shape mismatch and confirmed value difference"
    require(proc.returncode == 0 and "sorry" not in log, log[-1200:])
    axioms = re.search(rf"'{theorem}' depends on axioms: \[(.*?)\]", log)
    require(axioms and set(axioms[1].split(", ")) <= FOUNDATION, log)
    return {"theorem": theorem, "axioms": axioms[1].split(", "), "proof": sha(path / "Check.lean"),
            "mir": sha(path / "Captured.lean")}


def planner(out, repo):
    for name in ("snapshot.json", "probe.rs"):
        shutil.copy(EX / name, out)
    captures = prepare(out, repo)
    execution = replay(out)
    oracle = (out / "spec/Replay.lean").read_text()
    spec = oracle[oracle.index("def cap "):oracle.index("def tag ")]
    proofs, negative = {}, {}
    for kind, name, mutation in [("Budget", "effective_memory_budget", "double"),
                                 ("Fits", "memory_plan_fits", "equal")]:
        for side in ("gen", "live"):
            proof = spec + (EX / f"{side.title()}{kind}.lean.in").read_text() + (EX / f"{kind}.lean.in").read_text()
            theorem = "exact_" + kind.lower()
            key = side + "/" + name
            selected = ("vram_admission::" if side == "live" else "") + name
            proofs[key] = projection(out / key, selected, proof, theorem)
            if side == "live":
                mutant = out / ("capture_" + mutation)
                mutant.mkdir()
                for src in (out / "live").glob("*.rs"):
                    shutil.copy(src, mutant)
                shutil.copy(out / mutation / "mutated.txt", mutant / "vram_admission.rs")
                require(capture(mutant, "lib.rs", sorted(mutant.glob("*.rs")), selected)[0] == 0, mutation)
                negative[mutation] = projection(mutant / name, selected, proof, theorem, True)
    return dict(captures=captures, execution=execution, projections=proofs, negative=negative)


def probes(out, repo):
    require(run(repo, "git", "rev-parse", "HEAD").strip() == REV and
            not run(repo, "git", "status", "--porcelain"), "need clean pinned LeanSonic")
    env = dict(os.environ, LEAN_PATH=str(PIN / "share/anneal/prebuilt/lib"))
    lean = PIN / "lean/bin/lean"
    shutil.copy(EX / "Support.lean", out)
    (out / "admission.log").write_text(run(out, lean, "Support.lean", env=env))
    results = {}
    live = repo / "crates/leansonic-core/src/vram_admission.rs"
    src = live.read_text()
    start = src.index("const fn max_fit_layers(")
    helper = src[start:src.index("\n}", start)+2]
    funcs = {"checked": "pub fn checked(a:usize,b:usize)->usize { match a.checked_div(b) { Some(q)=>q, None=>0 } }",
             "max_fit_layers": "#[allow(dead_code)]\n" + helper}
    pairs = [(0,0),(0,1),(1,0),(1,1),(TOP,0),(TOP,TOP),(TOP,1),
             (TOP-2,1),(TOP-1,1),(TOP-1,2),(TOP//2,2),(TOP//2+1,2),(4,5),(5,5),(6,5)]
    cases = {"checked": [((9,k),9//k if k else 0) for k in (0,1,2,10)],
             "max_fit_layers": [((n,p,a),min(n,a//p) if p else n)
                                for n in (0,4,TOP) for p in (0,3,TOP)
                                for a in (0,9,11,12,13,15,TOP)]}
    for op, oracle in [("sub",lambda a,b:max(0,a-b)),("add",lambda a,b:min(TOP,a+b)),
                       ("mul",lambda a,b:min(TOP,a*b))]:
        name = "saturating_" + op
        funcs[name] = f"pub fn {name}(a:usize,b:usize)->usize {{ a.{name}(b) }}"
        cases[name] = [((a,b),oracle(a,b)) for a,b in pairs]
    for name, source in funcs.items():
        d = out / name
        d.mkdir()
        (d / "lib.rs").write_text(source + "\n")
        result = capture(d, "lib.rs", ["lib.rs"], name)
        sat = name.startswith("saturating_")
        projected = None
        if sat:
            path = d / name / "Captured.lean"
            require(result[0] == 0 and "CoreCallOp.numSaturating" + name[-3:].title() in path.read_text(), name)
            op = name[-3:]
            expected = {"sub": "a - b", "add": "min top (a+b)", "mul": "min top (a*b)"}[op]
            proof = f"""theorem shape : project program 0 = some ({op} (arg 0) (arg 1)) := by rfl
theorem exact_op (a b : Nat) : value program [a,b] = some ({expected}) := by
  simp [value, shape, E.val]
open Word64 Trusted.MirSemantics
theorem projected_core (m : MemoryState) (a b : Nat) (ha : a ≤ top) (hb : b ≤ top) :
    (value program [a,b]).map word =
      some (word ({expected})) ∧
    call m (.numSaturating{op.title()} .isize false) a b = .ok (.scalar (word ({expected})), m) := by
  rw [exact_op]
  exact ⟨rfl, Word64.{op} m a b ha hb⟩
#print axioms projected_core
"""
            projected = projection(path.parent, name, proof, "projected_core")
        else:
            require(result[0] == 1 and "usize>::checked_div" in str(result[2]), name)
        assertions = [f"assert_eq!({name}{args}, {expected});" for args,expected in cases[name]]
        (d / "main.rs").write_text('include!("lib.rs");\nfn main(){\n' + "\n".join(assertions) + "\n}\n")
        run(d, "rustc", "--edition=2024", "-Coverflow-checks=no", "-Cdebug-assertions=no", "main.rs")
        run(d, "./main")
        results[name] = dict(capture=result, typed=sat, symbolicV2=False if sat else None,
                             projection=projected, selected_unit_verified=False, native_passed=len(assertions))
    return results


def main():
    p = argparse.ArgumentParser()
    p.add_argument("repo", type=Path)
    p.add_argument("out", type=Path)
    p.add_argument("--planner", action="store_true", help="also project budget MIR and replay the planner")
    args = p.parse_args()
    out = args.out.resolve()
    out.mkdir()
    shutil.copy(EX / "Projection.lean", out)
    shutil.copy(EX / "Core.lean", out)
    env = dict(os.environ, LEAN_PATH=str(PIN / "share/anneal/prebuilt/lib"))
    run(out, PIN / "lean/bin/lean", "-o", "Projection.olean", "Projection.lean", env=env)
    (out / "core.log").write_text(run(out, PIN / "lean/bin/lean", "-o", "Core.olean", "Core.lean", env=env))
    result = dict(probes=probes(out, args.repo.resolve()),
                  scope="partial: core contracts and value projections, no Anneal unit proofs")
    if args.planner:
        result.update(planner(out, args.repo.resolve()))
    (out / "summary.json").write_text(json.dumps(result, indent=2) + "\n")
    with (out / "SHA256SUMS").open("x") as log:
        for file in sorted(out.rglob("*")):
            if file.is_file() and file.name != "SHA256SUMS":
                print(sha(file), " ", file.relative_to(out), sep="", file=log)
    print(result, sha(out / "SHA256SUMS"))


if __name__ == "__main__":
    main()
