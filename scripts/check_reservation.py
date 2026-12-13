"""Generate twice, check Lean invariants, extract Go, and audit three MIR bodies."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil

from check_roundtrip import FOUNDATION, anneal, require, run, sha, stage

EX = Path(__file__).resolve().parents[1] / "examples/reservation"
NAMES = ("accept", "advance", "balance")


def verify_target(d, name):
    target = d / name
    target.mkdir()
    shutil.copyfile(d / "lib.rs", target / "lib.rs")
    stage(target, name, (d / "Rules.lean").read_text(), EX)
    r = anneal(target, Path(os.environ["ANNEAL_DIR"]), name)
    require(sha(target / "lib.rs") == sha(d / "lib.rs"), "source mismatch")
    return r["status"]


def verify_all(d):
    with ThreadPoolExecutor(max_workers=3) as pool:
        return dict(zip(NAMES, pool.map(lambda n: verify_target(d, n), NAMES)))


def generate(d, lib):
    d.mkdir()
    (d / "policy").mkdir()
    (d / "go.mod").write_text("module example.org/reservation\n\ngo 1.23\n")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(d), str(lib)]))
    for p in EX.glob("*.lean"):
        shutil.copyfile(p, d / p.name)
    for p in EX.glob("main.*.in"):
        shutil.copyfile(p, d / p.name)

    def compile_module(name):
        return run(d, "lean", "-o", name + ".olean", name + ".lean", env=env)

    compile_module("Rules")
    audit = compile_module("Model")
    generated = ["lib.rs", "policy/policy_gen.go", "main.go", "main.rs"]
    for i in range(2):
        vectors = run(d, "lean", "--run", "Emit.lean", env=env)
        snapshot = (vectors, [sha(d / p) for p in generated])
        if i == 0:
            first = snapshot
            for p in generated:
                (d / p).unlink()
        else:
            require(snapshot == first, "nondeterministic generation")
    (d / "vectors.txt").write_text(vectors)
    run(d, "go2lean", "gen", "-lean", ".", "-root", "Factory", "./policy")
    compile_module("Factory/Gen/Policy")
    audit += compile_module("Bridge")
    (d / "axioms.txt").write_text(audit)
    for name in ("rejected", "reserve", "terminal", "once", "confirm", "unknown", "close",
                 "accept_exact", "advance_exact", "balance_exact", "step_exact"):
        lines = [l for l in audit.splitlines() if l.startswith("'" + name + "' ")]
        require(len(lines) == 1, "missing axiom report")
        line = lines[0]
        require(line.endswith("does not depend on any axioms") or
                ("depends on axioms: [" in line and line.endswith("]") and
                 set(line.split("[")[1][:-1].split(", ")) <= FOUNDATION), line)
    return vectors


def compare(d, vectors, negative):
    rows = [l.split() for l in vectors.splitlines()]
    oracle = {" ".join(r[:5]): " ".join(r[5:]) for r in rows}
    require(len(oracle) == len(rows) == 1280, "incomplete matrix")
    inputs = "\n".join(oracle) + "\n"
    run(d, "go", "build", "-o", "go-probe", ".", env=dict(os.environ, CGO_ENABLED="0"))

    def build():
        run(d, "rustc", "--edition=2024", "-C", "overflow-checks=no", "main.rs", "-o", "rust-probe")

    def check(binary):
        result = run(d, binary, data=inputs).splitlines()
        return [(k, v, got) for (k, v), got in zip(oracle.items(), result, strict=True) if v != got]

    build()
    for binary in ("./go-probe", "./rust-probe"):
        require(not check(binary), binary + " disagrees")
        state, left = "0", "3"
        # Feed the previous native output into each retry.
        for commit in ("false", "false", "true", "true"):
            key = f"{state} 1 {left} true {commit}"
            got = run(d, binary, data=key + "\n").strip()
            require(got == oracle[key], "retry failed")
            _, state, left = got.split()
    failures = {}
    if negative:
        for label, file, old, new in [
            ("swap", "main.rs", "i.state,i.requested,i.remaining", "i.state,i.remaining,i.requested"),
            ("auth", "lib.rs", "& a)", "& true)"),
            ("debit", "lib.rs", "if charge", "if !charge"),
            ("closed", "lib.rs", "s == 1", "s == 2")]:
            path = d / file
            original = path.read_text()
            require(original.count(old) == 1, label)
            try:
                path.write_text(original.replace(old, new))
                build()
                diffs = check("./rust-probe")
                require(diffs, label + " survived")
                witness = next(row for row in diffs if row[0].startswith("2 ")) if label == "closed" else diffs[0]
                failures[label] = [len(diffs), witness]
            finally:
                path.write_text(original)
        build()
        require(not check("./rust-probe"), "restoration failed")
    return failures


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--go-lib", required=True, type=Path)
    p.add_argument("--anneal", action="store_true")
    p.add_argument("--negative", action="store_true")
    opts = p.parse_args()
    d = opts.out.resolve()
    vectors = generate(d, opts.go_lib.resolve())
    failures = compare(d, vectors, opts.negative)
    print("Native 1280 pairs + 4 retry steps each", failures, flush=True)
    status = verify_all(d) if opts.anneal else dict.fromkeys(NAMES, "unverified")
    files = ["lib.rs", "policy/policy_gen.go", "Factory/Gen/Policy.lean", "axioms.txt",
             "vectors.txt", "main.go", "main.rs", "Model.lean", "Rules.lean", "Bridge.lean", "Emit.lean"]
    if opts.anneal:
        files += [n + "/" + file for n in NAMES for file in
                  ("Spec.lean", "Proof.lean", "request.json", "mir/request.json", "anneal.json", "inspect.log")]
    report = {"native_each": 1280, "retry_steps_each": 4, "mutations": failures,
              "go_exact": list(NAMES) + ["step_exact"], "mir": status,
              "sha256": {file: sha(d / file) for file in files}}
    (d / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
    print(status)
