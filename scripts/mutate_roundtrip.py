"""Run after a successful Linux roundtrip. Keep original evidence read-only."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import subprocess

from check_roundtrip import ANNEAL, require, run


def mutate(name, old, new, src, out, checkout):
    case = out / name
    case.mkdir()
    for path in ("lib.rs", "main.rs", "Spec.lean", "Proof.lean", "request.json"):
        shutil.copyfile(src / ("main.rs" if path == "main.rs" else name + "/" + path), case / path)
    rust = case / "lib.rs"
    code = rust.read_text()
    require(code.count(old) == 1, "unexpected generated Rust")
    rust.write_text(code.replace(old, new))
    run(case, "rustc", "--edition=2024", "-C", "overflow-checks=no", "main.rs", "-o", "probe")
    oracle = (src / "vectors.txt").read_text()
    observed = run(case, "./probe", data=oracle)
    (case / "observed.txt").write_text(observed)
    column = {"fits": 3, "remaining": 4}[name]
    mismatch = [x + " -> " + y for x, y in zip(oracle.splitlines(), observed.splitlines(), strict=True)
                if x.split()[column] != y.split()[column]]
    require(mismatch, "mutation survived comparison")
    print(name, "native differences", len(mismatch), mismatch[0], flush=True)
    result = subprocess.run(["cargo", "run", "--locked", "-p", "cargo-anneal", "--", "verify",
                             "--request", case / "request.json", "--receipt-out", case / "receipt.json",
                             "--artifacts", case / "mir"], cwd=checkout, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (case / "verify.log").write_text(result.stdout)
    require(result.returncode == 1 and "timeout" not in result.stdout.lower()
            and "Application type mismatch" in result.stdout and "symRunPaths" in result.stdout
            and "proof_failed in phase `audit`" in result.stdout,
            "expected proof failure, see " + str(case))
    print(name, "audit proof_failed, exit 1")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("linux", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    checkout = Path(os.environ["ANNEAL_DIR"])
    require(run(checkout, "git", "rev-parse", "HEAD").strip() == ANNEAL
            and not run(checkout, "git", "status", "--porcelain").strip(), "wrong Anneal checkout")
    args.out.mkdir()
    summary = json.loads((args.linux / "summary.json").read_text())
    with ThreadPoolExecutor(max_workers=2) as pool:
        jobs = []
        for name, old, new in (("fits", "bool { x <= y", "bool { x < y"),
                               ("remaining", "if x <= y", "if x > y")):
            require(summary["rust_mir_" + name] == "selected_unit_verified", "missing baseline")
            jobs.append(pool.submit(mutate, name, old, new, args.linux.resolve(), args.out.resolve(), checkout))
        for job in jobs:
            job.result()
