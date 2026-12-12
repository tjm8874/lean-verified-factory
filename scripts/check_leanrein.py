"""Verify the two policies at a pinned LeanRein revision in a disposable archive."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess

from check_roundtrip import run, require, sha

REV = "a2acdd40e7bee72412fe85c5d8f766e9b88030f2"
EX = Path(__file__).resolve().parents[1] / "examples/leanrein"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", required=True, type=Path)
    p.add_argument("--go-lib", required=True, type=Path)
    p.add_argument("--out", required=True, type=Path)
    args = p.parse_args()
    d = args.out.resolve()
    d.mkdir()
    src = d / "downstream"
    src.mkdir()
    require(run(args.repo, "git", "rev-parse", "HEAD").strip() == REV, "wrong revision")
    require(run(d, "go2lean", "version").strip() == "v0.5.0", "wrong go2lean")
    with (d / "source.tar").open("wb") as out:
        subprocess.run(["git", "archive", REV], cwd=args.repo, stdout=out, check=True)
    run(src, "tar", "-xf", str(d / "source.tar"))
    probe = src / "factoryprobe"
    (probe / "policy").mkdir(parents=True)
    shutil.copyfile(EX / "probe.go.in", probe / "main.go")
    shutil.copyfile(EX / "store_test.go.in", src / "internal/store/factory_test.go")
    for file in EX.glob("*.lean"):
        shutil.copyfile(file, d / file.name)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(d), str(args.go_lib.resolve())]), GOWORK="off")

    def compile_module(name):
        return run(d, "lean", "-o", name + ".olean", name + ".lean", env=env)

    compile_module("Rules")
    vectors = run(probe, "lean", "--run", str(d / "Emit.lean"), env=env)
    (d / "vectors.txt").write_text(vectors)
    run(probe, "go2lean", "gen", "-lean", str(d), "-root", "Generated", "./policy", env=env)
    compile_module("Generated/Gen/Policy")

    def extract():
        run(src, "go2lean", "gen", "-lean", str(d), "-root", "Live", "./internal/policy", env=env)
        compile_module("Live/Gen/Policy")

    store = ["go", "test", "./internal/store", "-run", "^TestFactoryStore$", "-count=1", "-v"]

    def normal(label):
        extract()
        require((d / "Live/Gen/Policy.lean").read_text() ==
                (src / "spec/LeanRein/Gen/Policy.lean").read_text().replace("LeanRein.Policy", "Live.Policy"),
                "checked-in extraction changed")
        audit = run(d, "lean", "Bridge.lean", env=env)
        for name in ("budget_live", "budget_generated", "effect_live", "effect_generated"):
            require(f"'{name}' does not depend on any axioms" in audit, name)
        require("'budget_math' depends on axioms: [propext, Classical.choice, Quot.sound]" in audit, audit)
        (d / (label + "-axioms.txt")).write_text(audit)
        comparison = run(src, "go", "run", "./factoryprobe", data=vectors, env=env)
        tests = run(src, *store, env=env)
        require("--- PASS: TestFactoryStore" in tests, tests)
        (d / (label + ".log")).write_text(comparison + tests)
        print(label, comparison, tests)

    normal("baseline")
    for path, old, new, cmd, cwd, diagnostic in [
        ("internal/policy/budget.go", "req <= dbProjCap-used", "req < dbProjCap-used",
         ["lean", "Bridge.lean"], d, "pure (decide (r < c - u))"),
        ("internal/store/ledger.go", "if !policy.AllowProjectBudget(int(effProj)",
         "if false && !policy.AllowProjectBudget(int(effProj)", store, src,
         "rejected reservation changed outcome b: <nil>")]:
        target = src / path
        original = target.read_text()
        require(original.count(old) == 1, old)
        try:
            target.write_text(original.replace(old, new))
            if cwd == d:
                extract()
            result = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True)
            (d / (target.stem + "-negative.log")).write_text(result.stdout)
            require(result.returncode == 1 and diagnostic in result.stdout
                    and "timeout" not in result.stdout.lower(), result.stdout)
            print(path, result.returncode, diagnostic)
        finally:
            target.write_text(original)
    normal("restored")
    files = ["Bridge.lean", "Rules.lean", "Emit.lean", "vectors.txt", "Live/Gen/Policy.lean",
             "Generated/Gen/Policy.lean", "downstream/factoryprobe/policy/policy.go",
             "downstream/internal/policy/budget.go", "downstream/internal/policy/policy.go",
             "downstream/internal/store/ledger.go", "downstream/internal/store/factory_test.go",
             "budget-negative.log", "ledger-negative.log", "restored-axioms.txt", "restored.log"]
    report = {"revision": REV, "budget_vectors": 1331, "authorization_vectors": 128,
              "sha256": {file: sha(d / file) for file in files}}
    (d / "summary.json").write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
