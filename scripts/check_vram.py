"""Linux x86-64 VRAM experiment. Keep capture, proof and replay independent."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import subprocess

from check_roundtrip import EXAMPLE, anneal, require, run, sha, stage

EX = EXAMPLE.parent / "vram"
REV = "f8ba0687614b4f6c2cf59c26b04255b7a3f41d9e"
PRIMITIVES = ("room", "strict", "within")
LIVE = ("effective_memory_budget", "memory_plan_fits", "solve_vram_plan")


def primitive(d, name):
    # Specialize the audited two-argument symbolic proof to unsigned usize.
    target = d / name
    target.mkdir()
    shutil.copyfile(d / "lib.rs", target / "lib.rs")
    template = "remaining" if name == "room" else "fits"
    for suffix in (".in", ".lean.in", "common"):
        src = "Symbolic.lean.in" if suffix == "common" else template + suffix
        dst = src if suffix == "common" else name + suffix
        text = (EXAMPLE / src).read_text().replace(".i32", ".isize")
        if name == "strict":
            text = text.replace(" ≤ ", " < ").replace(".cmp .le", ".cmp .lt").replace("intBleComp", "intBltComp")
        (target / dst).write_text(text)
    stage(target, name, (d / "Rules.lean").read_text(), target)
    receipt = anneal(target, Path(os.environ["ANNEAL_DIR"]), name)
    require(receipt["configuration"]["pointer_bits"] == 64 and
            sha(target / "lib.rs") == sha(d / "lib.rs"), "wrong word size or source")
    return receipt["status"]


def emit(d):
    shutil.copyfile(EXAMPLE / "Rules.lean", d / "Rules.lean")
    shutil.copyfile(EX / "Emit.lean", d / "Emit.lean")
    shutil.copyfile(EX / "planner.rs.in", d / "planner.rs.in")
    env = dict(os.environ, LEAN_PATH=str(d))
    run(d, "lean", "-o", "Rules.olean", "Rules.lean", env=env)
    run(d, "lean", "--run", d / "Emit.lean", env=env)


def prove(d):
    with ThreadPoolExecutor(max_workers=3) as pool:
        return dict(zip(PRIMITIVES, pool.map(lambda n: primitive(d, n), PRIMITIVES)))


def capture(d, root, files, name):
    tool = Path(shutil.which("rustc")).parents[2] / "bin/anneal-rustc-capture"
    args = [tool, "capture", "--crate-root", d / root, "--crate-name", "roundtrip",
            "--target", "x86_64-unknown-linux-gnu", "--source-root", d]
    for file in files:
        args.extend(["--source-file", d / file])
    out = d / name.split("::")[-1]
    proc = subprocess.run([*args, "--select", name, "--out-dir", out], cwd=d,
                          text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    out.with_suffix(".log").write_text(proc.stdout)
    r = json.loads(proc.stdout)
    if proc.returncode == 0:
        require(r["status"] == "captured" and r["selected_count"] == 1 and
                r["source_count"] == len(files) and (out / "Captured.lean").exists(), name)
    else:
        require(proc.returncode == 1 and r["status"] == "unsupported", proc.stdout)
    return [proc.returncode, r["status"], r.get("unsupported", [])]


def prepare(out, repo):
    require(run(repo, "git", "rev-parse", "HEAD").strip() == REV and
            not run(repo, "git", "status", "--porcelain"), "need clean pinned LeanSonic")
    for test in ("--check", "--self-test"):
        (out / (test + ".log")).write_text(run(repo, "python3", "tools/extract_vram_refinement.py", test))
    live = out / "live"
    live.mkdir()
    (live / "lib.rs").write_text("pub mod generated_spec; pub mod generated_sku_portability; pub mod vram_admission;\n")
    for name in ("generated_spec", "generated_sku_portability", "vram_admission"):
        shutil.copy(repo / "crates/leansonic-core/src" / (name + ".rs"), live)
    spec = out / "spec"
    env = dict(os.environ, LEAN_PATH=str(spec))
    for name in ("Axioms", "Proofs/VramAdmission", "Generated/VramAdmissionRustModel",
                 "Proofs/VramAdmissionRefinement"):
        path = Path("LeanSonic") / (name + ".lean")
        (spec / path).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(repo / "spec" / path, spec / path)
        (spec / path.with_suffix(".log")).write_text(
            run(spec, "lean", "-o", path.with_suffix(".olean"), path, env=env))
    shutil.copy(EX / "Replay.lean", spec)
    run(spec, "lean", "-o", "Replay.olean", "Replay.lean", env=env)
    (spec / "Audit.lean").write_text("""import Replay
open LeanSonic.Proofs.VramAdmissionRefinement
#print axioms satByRoom
#print axioms rust_solve_vram_plan_never_oom
#print axioms rust_solve_vram_plan_refines_nat_no_overflow
""")
    (spec / "audit.log").write_text(run(spec, "lean", "Audit.lean", env=env))
    gen = out / "gen"
    gen.mkdir()
    emit(gen)
    repro = out / "repro"
    repro.mkdir()
    (repro / "lib.rs").write_text("pub fn checked(a:usize,b:usize)->usize { match a.checked_div(b) { Some(q)=>q, None=>0 } }\n")
    results = {}
    for name in LIVE:
        results["live/" + name] = capture(live, "lib.rs", sorted(live.glob("*.rs")), "vram_admission::" + name)
        results["gen/" + name] = capture(gen, "generated.rs", ["generated.rs", "lib.rs"], name)
    results["minimal"] = capture(repro, "lib.rs", ["lib.rs"], "checked")
    require(all(results["live/" + n][0] == 0 for n in LIVE[:2]) and
            all("checked_div" in str(results[n][2]) for n in ("minimal", "live/solve_vram_plan")),
            "capture support changed, review scope")
    pin = Path(shutil.which("rustc")).parents[2]
    env = dict(os.environ, LEAN_PATH=str(pin / "share/anneal/prebuilt/lib"))
    shutil.copy(EX / "Support.lean", out)
    for path in [out / "Support.lean", *out.glob("*/*/Captured.lean")]:
        path.with_suffix(".log").write_text(run(out, pin / "lean/bin/lean", path, env=env))
    return results


def vectors(snapshot):
    top = 2**64 - 1

    def near(*points):
        return sorted({0, 1, top-1, top} | {x+i for x in points for i in (-1, 0, 1) if 0 <= x+i <= top})

    rows = set()
    for x, y, r, s in [(0,0,0,0), (3,5,2,7), (5,3,7,2), (top-1,1,1,0), (top,top,1,top)]:
        for u in (0,1):
            t = min(top, x+y+max(r,s))
            for v in near(r, s, x+r, t):
                for h in near(s, r, y+s, t):
                    rows.add((0,v,h,x,y,r,s,u))
    for price in (0,3,top):
        for flist in (0,1):
            for mode in range(4):
                for rate,ctx,n in [(0,2,2),(0,0,1),(0,1,0),(2,2,2),(top,2,2),(2,top,top)]:
                    rates = [1, 3, 5, 7]
                    rates[mode] = rate
                    base = 7 + (1 if mode == 3 else ctx)*n*rate + 3 + 4
                    for v in near(*(base+h+k*price for h in (2,8) for k in range(5))):
                        rows.add((1,v,7,4,price,8,2,*rates,3,4,flist,ctx,n,mode))
    for v in near(top):
        rows.add((1,v,*([0]*15)))
        rows.add((1,v,top,top,top,top,top,1,2,3,4,top,top,1,1,1,0))
    measured = []
    c = snapshot["config"]
    kv = 4*c["num_key_value_heads"]*c["head_dim"]*c["num_hidden_layers"]
    layers, price = len(snapshot["expert_bytes"]), max(snapshot["expert_bytes"])
    fixed, head = snapshot["fixed_bytes"], snapshot["head_bytes"]
    reserve = 512*2**20
    for gpu in snapshot["gpu"]:
        v = gpu["free_MiB"]*2**20
        measured.append((0,v,snapshot["host_available_KiB"]*1024,
                         fixed+layers*price+head+kv*2048,0,reserve,0,0))
        measured.append((1,v,fixed,layers,price,head,0,kv,0,0,0,0,reserve,0,2048,1,0))
    require(measured and all(0 <= x <= top for row in rows | set(measured) for x in row), "bad inputs")
    return sorted(rows), measured


def native(d, data, generated=False):
    flags = ["rustc", "--edition=2024", "-C", "overflow-checks=no", "-C", "debug-assertions=no"]
    run(d, *flags, "--crate-type=lib", "--crate-name=roundtrip", "generated.rs" if generated else "lib.rs")
    run(d, *flags, "--extern", "roundtrip=libroundtrip.rlib", d.parent / "probe.rs",
        *(["--cfg", "generated"] if generated else []))
    output = run(d, "./probe", data=data)
    (d / "native.txt").write_text(output)
    return output.splitlines()


def replay(out):
    spec, live = out / "spec", out / "live"
    synthetic, measured = vectors(json.loads((out / "snapshot.json").read_text()))
    rows = synthetic + measured
    data = "".join(" ".join(map(str, row)) + "\n" for row in rows)
    (out / "inputs.txt").write_text(data)
    oracle = run(spec, "lean", "--run", "Replay.lean", out / "inputs.txt",
                 env=dict(os.environ, LEAN_PATH=str(spec)))
    (out / "lean.txt").write_text(oracle)
    expected = oracle.splitlines()
    require(len(expected) == len(rows) and {x[0] for x in expected} == set("BARU"), "oracle")
    require(native(out / "gen", data, True) == expected, "generated mismatch")
    require(native(live, data) == expected, "live mismatch")
    changes = {
        "equal": ("free_vram_bytes > vram_needed", "free_vram_bytes >= vram_needed", 3),
        "double": ("shared_pool.saturating_sub(single_reserve)",
                   "shared_pool.saturating_sub(single_reserve).saturating_sub(single_reserve)", 1),
        "resident": ("let k = max_fit_layers(fp.expert_layers, fp.bytes_per_expert_layer, avail)",
                     "let k = max_fit_layers(fp.expert_layers, fp.bytes_per_expert_layer, avail).saturating_sub(1)", 1)}
    failures = {}
    for name, (a,b,index) in changes.items():
        d = out / name
        d.mkdir()
        for src in live.glob("*.rs"):
            shutil.copy(src, d)
        target = d / "vram_admission.rs"
        original = target.read_text()
        require(original.count(a) == 1, name)
        target.write_text(original.replace(a,b))
        actual = native(d,data)
        diffs = [i for i,(x,y) in enumerate(zip(expected,actual,strict=True)) if x != y]
        require(diffs and all(expected[i].split()[index] != actual[i].split()[index] for i in diffs), name)
        first = diffs[0]
        failures[name] = [len(diffs),rows[first],expected[first],actual[first]]
        shutil.copy(target, d / "mutated.txt")
        target.write_text(original)
        (d / "native.txt").rename(d / "mismatch.txt")
        require(native(d,data) == expected, "restore " + name)
    from collections import Counter
    return dict(synthetic=Counter(x[0] for x in expected[:len(synthetic)]),
                measured=expected[len(synthetic):], mutations=failures)


# Keep policy independent of the loops that schedule verification.
REQUIRED_LEAVES = {"room", "strict", "within"}
REQUIRED_PLANNERS = {side + "/" + fn for side in ("gen", "live")
                     for fn in ("effective_memory_budget", "memory_plan_fits", "solve_vram_plan")}


def missing_evidence(captures, proofs):
    captured = {k for k, v in captures.items() if v == [0, "captured", []]}
    verified = {k for k, v in proofs.items() if v == "selected_unit_verified"}
    return {"capture": sorted(REQUIRED_PLANNERS - captured),
            "proof": sorted((REQUIRED_PLANNERS | REQUIRED_LEAVES) - verified)}


def main():
    p = argparse.ArgumentParser()
    p.add_argument("repo", type=Path)
    p.add_argument("out", type=Path)
    p.add_argument("--strict", action="store_true",
                   help="require verified units for all three leaves and both versions of all planners")
    args = p.parse_args()
    out = args.out.resolve()
    out.mkdir()
    for name in ("snapshot.json", "probe.rs"):
        shutil.copy(EX / name, out)
    captures = prepare(out, args.repo.resolve())
    result = dict(captures=captures, execution=replay(out), proofs=prove(out / "gen"),
                  scope="partial: no whole planner MIR proofs")
    missing = missing_evidence(captures, result["proofs"])
    if args.strict:
        result["missing"] = missing
    (out / "summary.json").write_text(json.dumps(result, indent=2) + "\n")
    with (out / "SHA256SUMS").open("x") as log:
        for file in sorted(out.rglob("*")):
            if file.is_file() and file.name != "SHA256SUMS":
                print(sha(file), " ", file.relative_to(out), sep="", file=log)
    print(result, sha(out / "SHA256SUMS"))
    if args.strict and any(missing.values()):
        raise SystemExit("incomplete VRAM evidence, see summary.json")


if __name__ == "__main__":
    main()
