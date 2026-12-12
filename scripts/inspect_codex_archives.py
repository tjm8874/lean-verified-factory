"""Check historical #16–#20 evidence offline. This does not generate new proofs."""

import argparse
import json
from pathlib import Path
import shutil
import tempfile

from check_roundtrip import FEATURES, check_receipt, require
from reproduce_codex_cloud import (LIVE, PIN_MODEL, check_matrix, check_reference, compare_units,
                                   read, verify_report)
from setup_codex_cloud import CACHE, DATA, MODEL, digest, environment, ready, run
from vram_extension import evidence

V1 = {16: ("add",), 17: ("add", "fits", "remaining"), 18: ("accept", "advance", "balance")}


def unpack(saved, work):
    """Check both snapshots against the checkout before unpacking either."""
    archives = {"issue16-19-evidence.tar.zst": "earlier", "issue20-evidence.tar.zst": "vram"}
    lines = (DATA / "evidence.sha256").read_text().splitlines()
    expected = {file: sha for sha, file in map(str.split, lines)}
    require(expected.keys() == archives.keys(), "unexpected archive manifest")
    for file, sha in expected.items():
        shutil.copyfile(saved / file, work / file)
        require(digest(work / file) == sha, f"archive digest mismatch: {file}")
    for file, folder in archives.items():
        (work / folder).mkdir()
        run(work, "tar", "--zstd", "--no-same-owner", "--no-same-permissions", "-xf", file, "-C", folder)
    return expected


def inspect(unit, name, cli, env, *, model=PIN_MODEL, proof=None):
    receipt = read(unit / "anneal.json")
    sources = None
    if proof is not None:
        sources = sorted(f.name for f in unit.glob("*.rs") if f.name != "main.rs")
        require(evidence(receipt, unit) == proof, f"receipt summary mismatch: {unit}")
    check_receipt(receipt, unit, name, v2_sources=sources)
    require(receipt["model_manifest_sha256"] == model, f"model mismatch: {unit}")
    run(unit, cli, "inspect", unit / "anneal.json", "--verify-artifacts", unit / "mir",
        "--require-exact-artifacts", "--require-containment", "--require-untainted",
        "--allow-anneal-unstable", ",".join(FEATURES), env=env, capture=True)


def verify(work, cache):
    env = environment(cache, 2)
    env.update(CARGO_NET_OFFLINE="true", GOPROXY="off")
    pin = cache / "target/debug/cargo-anneal"
    ext = cache / "ext-target/release/cargo-anneal"
    early = work / "earlier"
    run(early, "sha256sum", "--quiet", "-c", DATA / "issue16-19.sha256")
    receipts = {"16-18": 0}
    references = 0
    for issue in range(16, 20):
        for step in (("local", "linux", "restored") if issue < 19 else ("",)):
            d = early / str(issue) / step
            verify_report(d)
            if step in ("restored", ""):
                references += check_reference(str(issue), d)
            if step in ("linux", "restored"):
                for name in V1[issue]:
                    inspect(d if issue == 16 else d / name, name, pin, env)
                    receipts["16-18"] += 1

    vram = work / "vram"
    for stage in ("pinned", "final", "division", "livecall", "model-final"):
        run(vram / stage, "sha256sum", "--quiet", "-c", "SHA256SUMS")
    for stage in ("pinned", "final", "division"):
        d = vram / stage
        summary = read(d / "summary.json")
        if stage == "division":
            require(summary["missing"] == [LIVE] and summary["model"] == MODEL, "wrong helper experiment")
        else:
            code = int((vram / (stage + ".exit")).read_text())
            check_matrix(summary, code, stage == "final")
        pinned = stage == "pinned"
        for key, proof in summary["proofs"].items():
            unit = d / "option" if key == "option" else d / "units" / key
            inspect(unit, proof["name"], pin if pinned else ext, env,
                    model=PIN_MODEL if pinned else MODEL, proof=proof)
        receipts[stage] = len(summary["proofs"])
    require(receipts == {"16-18": 14, "pinned": 9, "final": 10, "division": 11}, "receipt count changed")
    compare_units(vram / "pinned", vram / "final")
    references += check_reference("20", vram / "final") + check_reference("20-extended", vram / "final")
    return {"inspected_receipts": receipts, "reference_files": references,
            "inspectors": {"pinned": digest(pin), "extended": digest(ext)}}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("saved", type=Path, help="directory containing both downloaded .tar.zst files")
    p.add_argument("--cache", type=Path, default=CACHE)
    args = p.parse_args()
    cache = args.cache.expanduser().resolve()
    ready(cache)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        archives = unpack(args.saved, work)
        result = verify(work, cache)
        print(json.dumps({"archives": archives, **result}, indent=2))


if __name__ == "__main__":
    main()
