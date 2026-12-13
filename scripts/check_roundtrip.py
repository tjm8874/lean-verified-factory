"""Compile the shared scalar example, replay Go proofs and optionally probe Anneal."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import platform
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

EXAMPLE = Path(__file__).resolve().parents[1] / "examples/roundtrip"
ANNEAL = "fa4cceef8c98c83f76a34fec744513439d46f5bb"
PROOF = "tests/corpora/scalar_specs/u32_wrapping_add_expr/Proof.lean"
LEAN = "leanprover/lean4:v4.36.0"
# Observed on the pinned release in #15. Stability and taint are independent.
CARTRIDGES = ("mir_ast", "mir_semantics")
FEATURES = {"capture_alpha": "capture", **dict.fromkeys(CARTRIDGES, "cartridge")}
TARGETS = ("add", "fits", "remaining")
FOUNDATION = {"propext", "Quot.sound", "Classical.choice"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(cwd, *args, data=None, env=None):
    result = subprocess.run(args, check=False, cwd=cwd, env=env, input=data, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(f"{args[0]} failed ({result.returncode})\n{result.stdout[-3000:]}")
    return result.stdout


def generate(out):
    (out / "policy").mkdir()
    for name in ("Rules.lean", "Bridge.lean", "Emit.lean"):
        shutil.copyfile(EXAMPLE / name, out / name)
    run(out, "lean", "-o", "Rules.olean", "Rules.lean")
    vectors = run(out, "lean", "--run", "Emit.lean")
    rows = [line.split() for line in vectors.splitlines()]
    require(len(rows) == 81 and all(len(row) == 5 for row in rows)
            and len({tuple(row[:2]) for row in rows}) == 81, "invalid oracle")
    (out / "vectors.txt").write_text(vectors)
    (out / "go.mod").write_text("module example.org/roundtrip\n\ngo 1.23\n")
    for name in TARGETS:
        target = out / name
        target.mkdir()
        shutil.copyfile(out / "lib.rs", target / "lib.rs")
        stage(target, name, (out / "Rules.lean").read_text())
    return vectors


def stage(out, name, rules, example=EXAMPLE):
    template = "MirSpec.lean.in" if name == "add" else name + ".in"
    spec = (example / template).read_text()
    if name != "add":
        (out / "Proof.lean").write_text(((example / "Symbolic.lean.in").read_text() + "\n"
                                         if (example / "Symbolic.lean.in").exists() else "")
                                        + (example / (name + ".lean.in")).read_text())
    require(spec.count("-- RULES") == 1, "missing shared Lean rules")
    (out / "Spec.lean").write_text(spec.replace("-- RULES", rules))
    write_request(out, name)


def write_request(out, name, root="lib.rs", sources=("lib.rs",)):
    request = {
        "schema_version": 1,
        "compilation": {"source_root": ".", "crate_root": root, "crate_name": "roundtrip",
                        "source_files": sorted(sources), "overflow_checks": False},
        "scope": {"kind": "selected_unit", "roots": [name]},
        "proof": {"source_root": ".", "sources": [
            {"module": name, "path": name + ".lean", "role": role}
            for name, role in (("Spec", "specification"), ("Proof", "proof"))]},
    }
    (out / "request.json").write_text(json.dumps(request, indent=2) + "\n")


def check_go(out, lib):
    require(run(out, "go2lean", "version").strip() == "v0.5.0", "expected go2lean v0.5.0")
    require((lib / "Go2Lean.olean").is_file(), "build Go2Lean and point --go-lib at its olean directory")
    run(out, "go2lean", "gen", "-lean", ".", "-root", "Factory", "./policy")
    os.environ["LEAN_PATH"] = os.pathsep.join((str(out), str(lib)))
    model = "Factory/Gen/Policy"
    run(out, "lean", "-o", model + ".olean", model + ".lean")
    report = run(out, "lean", "-o", "Bridge.olean", "Bridge.lean")
    (out / "axioms.txt").write_text(report)
    for name in ("add_exact", "fits_exact", "remaining_exact"):
        require(f"'Factory.{name}' does not depend on any axioms" in report,
                f"{name} must be axiom-free")
    for name in ("add_contract", "fits_contract"):
        prefix = f"'Factory.{name}' depends on axioms: ["
        lines = [line for line in report.splitlines() if line.startswith(prefix)]
        require(len(lines) == 1 and lines[0].endswith("]")
                and set(lines[0][len(prefix):-1].split(", ")) <= FOUNDATION, f"unexpected axioms for {name}")
    # Only the extracted module is imported. go2lean's proof templates are not evidence.
    shutil.rmtree(out / "Factory/Proofs")
    (out / "Factory.lean").write_text("import Bridge\n")


def compare(out, vectors):
    (out / "main.go").write_text('''package main
import ("fmt"; "example.org/roundtrip/policy")
func main() {
    var x, y uint32
    var sum, left uint32
    var fits bool
    for {
        if _, err := fmt.Scan(&x, &y, &sum, &fits, &left); err != nil { return }
        fmt.Println(x, y, policy.Add(x,y), policy.Fits(x,y), policy.Remaining(x,y))
    }
}
''')
    (out / "main.rs").write_text('''#[path = "lib.rs"] mod policy;
fn main() {
    for line in std::io::stdin().lines() {
        let line = line.unwrap();
        let mut fields = line.split_whitespace();
        let x = fields.next().unwrap().parse::<u32>().unwrap();
        let y = fields.next().unwrap().parse::<u32>().unwrap();
        println!("{} {} {} {} {}", x, y, policy::add(x,y), policy::fits(x,y), policy::remaining(x,y));
    }
}
''')
    run(out, "go", "build", "-trimpath", "-o", "go-probe", ".", env=dict(os.environ, CGO_ENABLED="0"))
    run(out, "rustc", "--edition=2024", "-C", "overflow-checks=no", "main.rs", "-o", "rust-probe")
    for probe in ("go-probe", "rust-probe"):
        result = run(out, "./" + probe, data=vectors)
        require(result == vectors, f"{probe} differs from the Lean oracle")


def check_receipt(r, out, name="add", *, v2_sources=None):
    """Postconditions on a fresh verifier run. Never accept a supplied receipt as proof."""
    cfg = r["configuration"]
    sources = ["lib.rs"] if v2_sources is None else sorted(v2_sources)
    root = "Trusted.MirSemantics.UnitTheorem"
    if v2_sources is not None:
        root += "V2"
        require(sources and cfg["pointer_bits"] == 64 and cfg["debug_assertions"] is False
                and cfg["declared_source_files"] == sources and cfg["panic"] == "unwind"
                and cfg["crate_root"] == ("generated.rs" if "generated.rs" in sources else "lib.rs"),
                "different V2 build or source set")
    require(r["schema_version"] == 3 and r["status"] == "selected_unit_verified"
            and r["taint_reasons"] == [] and r["experimental"] is True
            and r["elaboration_sandbox"] in ("linux_bwrap", "linux_landlock_seccomp"),
            "unclean or unsupported Anneal result")
    observed = r["observed_anneal_unstable_features"]
    require(isinstance(r["candidate_features"], list)
            and sorted(r["candidate_features"]) == sorted(CARTRIDGES)
            and isinstance(observed, list) and len(observed) == len(FEATURES)
            and all({"id": name, "source": origin} in observed for name, origin in FEATURES.items()),
            "unexpected Anneal feature set or provenance")
    require(r["scope"]["kind"] == "selected_unit" and r["scope"]["roots"] == [name]
            and not r["scope"].get("instantiations")
            and len(r["selected"]) == 1 and r["selected"][0]["path"] in (name, "roundtrip::" + name),
            "different MIR scope")
    require(cfg["crate_name"] == "roundtrip" and cfg["target"] == "x86_64-unknown-linux-gnu"
            and cfg["edition"] == "2024" and cfg["overflow_checks"] is False, "different build profile")
    require(r["request_sha256"] == sha(out / "mir/request.json")
            and r["sources"] == [{"relative_path": f, "sha256": sha(out / f)} for f in sources],
            "request or Rust source drift")
    audit = r["audit"]
    require(audit["theorem"] == "Proof.verify" and audit["specification"] == "Spec.specs"
            and audit["canonicalRoot"] == root
            and audit["exactType"] is True and audit["replay"] is True
            and type(audit["replayedDeclarations"]) is int and audit["replayedDeclarations"] > 0
            and isinstance(audit["kernelsPassed"], list) and "con-ron" in audit["kernelsPassed"]
            and audit["sorryDeclarations"] == [], "incomplete or mismatched proof audit")
    for module, role in (("Spec", "specification"), ("Proof", "proof")):
        entries = [a for a in audit["sources"] if a["module"] == module]
        require(len(entries) == 1 and entries[0]["role"] == role
                and entries[0]["sourceSha256"] == sha(out / (module + ".lean")), "Lean source drift")
    require(isinstance(audit["axioms"], list) and set(audit["axioms"]) <= FOUNDATION
            and r.get("sorry_declarations", []) == [] and r.get("spec_warnings", []) == [],
            "unsupported proof assumptions or warnings")


def anneal(out, checkout, name="add", *, v2_sources=None):
    require((sys.platform, platform.machine()) == ("linux", "x86_64"),
            "Anneal requires x86_64 Linux with glibc")
    require(checkout is not None and run(checkout, "git", "rev-parse", "HEAD").strip() == ANNEAL
            and not run(checkout, "git", "status", "--porcelain").strip(),
            "expected a clean Anneal checkout at " + ANNEAL)
    # Use an upstream proof dependency in the disposable build only. The property is ours.
    if name == "add":
        (out / "Proof.lean").write_text(run(checkout, "git", "show", f"{ANNEAL}:{PROOF}"))
    receipt = out / "anneal.json"
    cli = ("cargo", "run", "--locked", "-p", "cargo-anneal", "--")
    log = run(checkout, *cli, "verify", "--request", str(out / "request.json"), "--receipt-out", str(receipt),
              "--artifacts", str(out / "mir"))
    (out / "anneal.log").write_text(log)
    result = json.loads(receipt.read_text())
    check_receipt(result, out, name, v2_sources=v2_sources)
    inspection = run(checkout, *cli, "inspect", str(receipt),
                     "--verify-artifacts", str(out / "mir"), "--require-exact-artifacts",
                     "--require-untainted", "--require-containment",
                     "--allow-anneal-unstable", ",".join(FEATURES))
    (out / "inspect.log").write_text(inspection)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path, help="fresh artifact directory")
    parser.add_argument("--go-lib", required=True, type=Path, help="Go2Lean .lake/build/lib/lean")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--local", action="store_true", help="Go proofs and native parity only")
    mode.add_argument("--anneal", type=Path, help="pinned Anneal checkout with setup completed")
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    os.environ.update(ELAN_TOOLCHAIN=LEAN, LEAN_PATH=str(out), GOWORK="off", GOFLAGS="")
    with tempfile.TemporaryDirectory() as tmp:
        os.environ.setdefault("GOCACHE", tmp)
        vectors = generate(out)
        check_go(out, args.go_lib.resolve())
        compare(out, vectors)
    print("Go Add, Fits, Remaining: kernel checked. Native Go and Rust: 81 pairs match Lean.", flush=True)
    if args.anneal:
        # Anneal resolves its own pinned Lean toolchain.
        del os.environ["ELAN_TOOLCHAIN"], os.environ["LEAN_PATH"]
        def verify(name):
            target = out / name
            require(sha(target / "lib.rs") == sha(out / "lib.rs"), "different Rust source")
            return anneal(target, args.anneal.resolve(), name)

        with ThreadPoolExecutor(max_workers=3) as pool:
            results = dict(zip(TARGETS, pool.map(verify, TARGETS)))
    summary = {"go_exact": [n.capitalize() for n in TARGETS], "native_pairs": 81,
               "sha256": {p: sha(out / p) for p in ("Rules.lean", "Emit.lean", "Bridge.lean",
                          "Factory/Gen/Policy.lean", "policy/policy_gen.go", "lib.rs",
                          "axioms.txt", "vectors.txt")}}
    for name in TARGETS:
        status = results[name]["status"] if args.anneal else "unverified"
        summary["rust_mir_" + name] = status
        print("Rust MIR", name, status)
        files = ["lib.rs", "Spec.lean", "request.json"]
        if args.anneal:
            result = results[name]
            summary["anneal_rev"] = ANNEAL
            summary.setdefault("rust_mir_evidence", {})[name] = {
                "experimental": result["experimental"],
                "features": result["observed_anneal_unstable_features"],
                "assumptions": result["assumptions"], "deferred": result["deferred"],
                "replayed": result["audit"]["replayedDeclarations"],
                "kernels": result["audit"]["kernelsPassed"],
            }
            files.extend(["anneal.json", "mir/request.json", "Proof.lean", "inspect.log"])
        for item in files:
            summary["sha256"][name + "/" + item] = sha(out / name / item)
    (out / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, RuntimeError, TypeError) as exc:
        sys.exit(f"roundtrip failed: {exc}")
