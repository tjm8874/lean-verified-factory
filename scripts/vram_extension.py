"""Explicit opt-in for the reviewed usize checked-division experiment.

The original distribution remains available to reproduce its capture failure.
Validate both the source diff and the actual model used for every receipt.
"""

import json
import os
import shutil
from pathlib import Path

from check_roundtrip import ANNEAL, FEATURES, check_receipt, require, run, sha

PATCH = "e59fe517d2ff115772af5a5e83dab4a2cc93106a668364040e025900b0639696"
MODEL = "36b0b6caec835450d3b2a3c3356da9941bb03c473fd7ad9d45498777cbea7a2f"


def identify(extension, bins, out):
    require(not run(extension, "git", "status", "--porcelain"), "dirty extension")
    patch = out / "checked-div.patch"
    patch.write_text(run(extension, "git", "diff", "--binary", ANNEAL, "HEAD"))
    require(sha(patch) == PATCH, "unexpected changes to Anneal")
    return {"extension": run(extension, "git", "rev-parse", "HEAD").strip(),
            "cli": sha(bins / "cargo-anneal"), "capture": sha(bins / "anneal-rustc-capture"),
            "model": MODEL, "patch": sha(patch)}


def configured(out):
    root, bins = (os.environ.get(k) for k in ("VRAM_ANNEAL_EXTENSION", "VRAM_ANNEAL_BIN"))
    if not root and not bins:
        return None, None
    require(root and bins, "set both VRAM_ANNEAL_EXTENSION and VRAM_ANNEAL_BIN or neither")
    bins = Path(bins).resolve()
    return bins, identify(Path(root).resolve(), bins, out)


def command(unit, bins):
    pin = Path(shutil.which("rustc")).parents[2]
    return [bins / "cargo-anneal", "verify", "--capture", bins / "anneal-rustc-capture",
            "--sysroot", pin / "rust", "--lean", pin / "lean/bin/lean",
            "--request", unit / "request.json", "--artifacts", unit / "mir",
            "--receipt-out", unit / "anneal.json", "--lean-memory-mb", "12288"]


def verify(unit, bins, identity):
    req = json.loads((unit / "request.json").read_text())
    selected, = req["scope"]["roots"]
    receipt = unit / "anneal.json"
    artifacts = unit / "mir"
    require(sha(bins / "cargo-anneal") == identity["cli"], "CLI drift")
    log = run(unit, *command(unit, bins), "--export-lean-lib")
    (unit / "anneal.log").write_text(log)
    result = json.loads(receipt.read_text())
    check_receipt(result, unit, selected, v2_sources=req["compilation"]["source_files"])
    require(result["capture_binary_sha256"] == identity["capture"] and
            result["model_manifest_sha256"] == MODEL, "unexpected extension build")
    inspection = run(unit, bins / "cargo-anneal", "inspect", receipt, "--verify-artifacts", artifacts,
                     "--require-exact-artifacts", "--require-untainted", "--require-containment",
                     "--allow-anneal-unstable", ",".join(FEATURES))
    (unit / "inspect.log").write_text(inspection)
    return result


def evidence(result, unit):
    selected, = result["scope"]["roots"]
    return {"name": selected, "receipt": sha(unit / "anneal.json"), "status": result["status"],
            "theorem": result["audit"]["canonicalRoot"], "kernels": result["audit"]["kernelsPassed"],
            "axioms": result["audit"]["axioms"], "replayed": result["audit"]["replayedDeclarations"]}


def admit(out, source, fn, capture, pin, lib, count):
    out.mkdir()
    for src in source.glob("*.rs"):
        shutil.copy(src, out)
    selected = "vram_admission::" + fn if count else "checked"
    args = [capture, "capture", "--sysroot", pin / "rust", "--crate-root", out / "lib.rs",
            "--crate-name", "roundtrip", "--target", "x86_64-unknown-linux-gnu", "--source-root", out]
    for src in sorted(out.glob("*.rs")):
        args.extend(["--source-file", src])
    path = out / fn
    (out / "capture.log").write_text(run(out, *args, "--select", selected, "--out-dir", path))
    manifest = json.loads((path / "capture.json").read_text())
    bodies = manifest["program"]["bodies"]
    require(manifest["compiler"]["commit"] == "f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1"
            and [e["path"] for e in manifest["selected"]] == [selected]
            and manifest["program"]["mir_profile_version"] == 2
            and len(bodies) == (count or 1) and all(b["blocks"] and not b.get("is_external") for b in bodies)
            and (path / "Captured.lean").read_text().count("CoreCallOp.usizeCheckedDiv") == 1,
            "missing checked_div or unexpected bodies")
    lean = pin / "lean/bin/lean"
    env = dict(os.environ, LEAN_PATH=f"{path}:{lib}")
    run(path, lean, "-M8192", "-o", "Captured.olean", "Captured.lean", env=env)
    (path / "Admission.lean").write_text("""import Trusted.MirSemantics
import Captured
open Trusted.MirSemantics Captured
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
""" + "".join(f"example : BodyStaticAdmittedV2 program body_{i} = true := by decide\n"
              for i in range(len(bodies))))
    (path / "admission.log").write_text(run(path, lean, "-M8192", "Admission.lean", env=env))
    return {"static": len(bodies), "mir": sha(path / "Captured.lean")}
