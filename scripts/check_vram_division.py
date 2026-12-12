"""Independently test the experimental Anneal usize::checked_div extension.

Keep fixed-release evidence separate. No inferred receipts for callers.
"""

import argparse
import json
import shutil
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from check_roundtrip import check_receipt, require, run, sha, write_request
from check_vram import REV
from check_vram_units import EXPECTED, LAYERS, SOLVER, missing_units
from vram_extension import admit, evidence, identify, verify
from vram_proof import header, template

def option(out):
    out.mkdir()
    (out / "lib.rs").write_text(
        "pub fn quotient(a: usize, b: usize) -> Option<usize> { a.checked_div(b) }\n"
    )
    write_request(out, "quotient")
    (out / "Spec.lean").write_text(template("QuotientSpec"))
    common = template("Common").split("theorem binary_ok")[0]
    (out / "Proof.lean").write_text(header() + common + template("Quotient") + template("Verify"))
    (out / "main.rs").write_text("""use roundtrip::quotient;
fn main() {
    assert_eq!(usize::BITS, 64);
    for (a, b, expected) in [(1,0,None), (1,2,Some(0)), (usize::MAX,1,Some(usize::MAX))] {
        let q = quotient(a,b);
        assert_eq!(q, expected);
        println!("{a}/{b} = {q:?}");
    }
}
""")
    flags = ["rustc", "--edition=2024", "-Coverflow-checks=no", "-Cdebug-assertions=no"]
    run(out, *flags, "--crate-name=roundtrip", "--crate-type=lib", "lib.rs")
    run(out, *flags, "--extern", "roundtrip=libroundtrip.rlib", "main.rs")
    (out / "native.txt").write_text(run(out, "./main"))


def live_layer(source, out):
    out.mkdir(parents=True)
    files = sorted(f.name for f in source.glob("*.rs"))
    for file in files:
        shutil.copy(source / file, out)
    write_request(out, "vram_admission::" + LAYERS, "lib.rs", files)
    quotient = template("QuotientSpec").split("def goal")[0]
    layers = "def layers" + template("LayerSpec").split("def layers")[1]
    (out / "Spec.lean").write_text(quotient + layers)
    imports = header().replace("import Expected", """import Expected
import Anneal.MirWp.LeBytesBridge
import Anneal.MirWp.ProofErgonomics""")
    common = template("Common").split("theorem binary_ok")[0]
    contract = template("Quotient").split("theorem correct")[0]
    (out / "Proof.lean").write_text(
        imports + common + contract + template("LiveLayer") + template("Verify")
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("repo", "baseline", "extension", "bin", "out"):
        parser.add_argument(key, type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    repo, base, ext, bins, out = (p.resolve() for p in (
        args.repo, args.baseline, args.extension, args.bin, args.out))
    pin = Path(shutil.which("rustc")).parents[2]
    capture = bins / "anneal-rustc-capture"
    out.mkdir()
    require(run(repo, "git", "rev-parse", "HEAD").strip() == REV
            and not run(repo, "git", "status", "--porcelain"), "LeanSonic drift")
    for name in ("vram_admission", "generated_spec", "generated_sku_portability"):
        file = name + ".rs"
        require(sha(base / "live" / file) == sha(repo / "crates/leansonic-core/src" / file), file)
    identity = identify(ext, bins, out)
    old = json.loads((base / "summary.json").read_text())
    require(all(old["baseline"][k][:2] == [1, "unsupported"] and
                "checked_div" in str(old["baseline"][k][2])
                for k in ("minimal", "live/" + SOLVER)), "missing fixed-version failure")
    option(out / "option")
    require(missing_units(old["captures"], old["proofs"]) == ["live/" + SOLVER],
            "unexpected fixed proof set")
    helper = "live/" + LAYERS
    jobs = {"option": out / "option", helper: out / "units" / helper}
    live_layer(base / "live", jobs[helper])
    for key in sorted(EXPECTED):
        clean = base / "units" / key
        prior = clean / "anneal.json"
        require(sha(prior) == old["proofs"][key]["receipt"], "receipt drift " + key)
        side, fn = key.split("/")
        selected = ("vram_admission::" if side in ("live", "guarded") else "") + fn
        check_receipt(json.loads(prior.read_text()), clean, selected,
                      v2_sources=sorted(f.name for f in clean.glob("*.rs")))
        d = out / "units" / key
        d.mkdir(parents=True)
        for src in [*clean.glob("*.rs"), clean / "Spec.lean", clean / "Proof.lean", clean / "request.json"]:
            shutil.copy(src, d)
        jobs[key] = d
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        proofs = dict(zip(jobs, pool.map(lambda d: evidence(verify(d, bins, identity), d), jobs.values()), strict=True))
    for key in EXPECTED:
        mir = "mir/capture/Captured.lean"
        require(sha(jobs[key] / mir) == sha(base / "units" / key / mir), "capture drift " + key)
    lib = out / "option/mir/lean-lib"
    admission = {fn: admit(out / fn, base / ("live" if n else "repro"), fn, capture, pin, lib, n)
                 for fn, n in [("checked", 0), (LAYERS, 1), (SOLVER, 6)]}
    require(admission[LAYERS]["mir"] == sha(jobs[helper] / "mir/capture/Captured.lean"),
            "different helper capture")
    summary = {**identity, "proofs": proofs, "admission": admission,
               "missing": missing_units(dict.fromkeys(proofs, "typed"), proofs), "baseline": sha(base / "summary.json")}
    (out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    with (out / "SHA256SUMS").open("x") as log:
        for file in sorted(out.rglob("*")):
            if file.is_file() and file.name != "SHA256SUMS":
                print(sha(file), " ", file.relative_to(out), sep="", file=log)
    print(sha(out / "SHA256SUMS"))


if __name__ == "__main__":
    main()
