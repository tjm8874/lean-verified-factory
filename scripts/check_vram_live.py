"""Check the real solver's layer call using a fresh extension run."""

import argparse
import json
import os
import shutil
from pathlib import Path

from check_roundtrip import FOUNDATION, require, run, sha
from check_vram_division import MODEL, PATCH
from check_vram_units import LAYERS, SOLVER
from vram_proof import UNITS


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("division", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    root, out = args.division.resolve(), args.out.resolve()
    out.mkdir()
    run(root, "sha256sum", "--quiet", "-c", "SHA256SUMS")
    report = json.loads((root / "summary.json").read_text())
    helper = root / "units/live" / LAYERS
    capture = root / SOLVER / SOLVER / "Captured.lean"
    require(report["model"] == MODEL and report["patch"] == PATCH
            and report["admission"][SOLVER] == {"static": 6, "mir": sha(capture)}
            and report["proofs"]["live/" + LAYERS]["receipt"] == sha(helper / "anneal.json"),
            "unexpected capture or extension")
    shutil.copy(capture, out)
    shutil.copy(helper / "Spec.lean", out)
    proof = (helper / "Proof.lean").read_text().split("abbrev em :=")[0]
    require("theorem restore " in proof and "theorem correct " not in proof, "helper proof layout")
    (out / "Memory.lean").write_text(
        proof.replace("import Expected", "import Captured\nimport Spec") + "\nend Proof\n"
    )
    for name in ("Stack.lean", "Call.lean"):
        shutil.copy(UNITS / "live" / name, out)
    lean = Path(shutil.which("rustc")).parents[2] / "lean/bin/lean"
    env = dict(os.environ, LEAN_PATH=f"{out}:{helper}/mir/lean-lib")
    with (out / "proof.log").open("x") as log:
        for name in ("Captured", "Spec", "Memory", "Stack", "Call"):
            log.write(run(out, lean, "-M8192", "-o", name + ".olean", name + ".lean", env=env))
    log = (out / "proof.log").read_text()
    marker = "'layer_call' depends on axioms: ["
    require(log.count(marker) == 1 and set(log.split(marker)[1].split("]")[0].split(", ")) <= FOUNDATION,
            "unexpected axioms or missing theorem")
    result = {"scope": "live solver bb18 terminator to bb19 entry with initialized arguments",
              "solver_verified": False, "capture": sha(capture), "division": sha(root / "SHA256SUMS")}
    (out / "summary.json").write_text(json.dumps(result, indent=2) + "\n")
    files = sorted(f for f in out.iterdir() if f.is_file())
    (out / "SHA256SUMS").write_text("".join(f"{sha(f)}  {f.name}\n" for f in files))
    print(result, sha(out / "SHA256SUMS"))


if __name__ == "__main__":
    main()
