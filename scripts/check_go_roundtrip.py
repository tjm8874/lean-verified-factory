#!/usr/bin/env python3
"""Lean → Go → Lean with native replay, con-ron and mutation tests. No Rust or GPU required."""
import argparse
import json
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys

import go_examples as examples
import go_leanrein as rein
import go_roundtrip
from go_roundtrip import (LOCK, PIN, ROOT, SDK, configure, require, resolve_revision, run, sha,
                          use_sdk, validate_sdk)

STAGES = (("17", "roundtrip", 6), ("18", "reservation", 8), ("19", "leanrein", 11))


def reference_check(report, expected):
    require(report["leanrein"]["revision"] == PIN, "reference requires #19 revision")
    counts = {}
    for key, stage, count in STAGES:
        locked = expected[key]
        require(len(locked) == count, f"#{key} reference coverage changed")
        for name, digest in locked.items():
            require(report[stage]["sha256"].get(name) == digest, f"#{key} drift: {name}")
        counts[key] = count
    return counts


def shared_files(report):
    result = {}
    for stage in ("roundtrip", "reservation"):
        names = examples.SHARED + (examples.EXTRA if stage == "reservation" else ())
        for name in names:
            result[f"{stage}/{name}"] = report[stage]["sha256"][name]
    return result


def check_shared(text, files):
    """Compare manifest entries as data. Never open a path supplied by the other host."""
    seen = set()
    for line in text.splitlines():
        entry = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        require(entry, "invalid shared SHA-256 entry")
        digest, name = entry.groups()
        require(name not in seen and files.get(name) == digest, f"duplicate or changed shared file: {name}")
        seen.add(name)
    require(seen == set(files), f"missing shared files: {sorted(set(files) - seen)}")
    return len(seen)


def toolchain(out, lib):
    require((lib / "Go2Lean.olean").is_file(), f"missing Go2Lean.olean under {lib}")
    versions = {tool: run(out, tool, option).strip() for tool, option in
                [("lean", "--version"), ("go", "version"), ("go2lean", "version")]}
    require("version 4.36.0," in versions["lean"] and versions["go2lean"] == "v0.5.0",
            "expected Lean 4.36.0 and go2lean v0.5.0")
    prefix = Path(run(out, "lean", "--print-prefix").strip()) / "bin"
    binaries = {name: sha(prefix / name) for name in ("lean", "leanexport", "con-ron")}
    binaries.update({name: sha(Path(shutil.which(name))) for name in ("go", "go2lean")})
    return {"tools": versions, "binaries": binaries, "go2lean_olean": sha(lib / "Go2Lean.olean")}


def factory():
    info = {"version": json.loads((ROOT / "plugin.json").read_text())["version"]}
    files = [Path(__file__), *(Path(m.__file__) for m in (examples, rein, go_roundtrip)),
             LOCK / "expected.json"]
    info["sources"] = {p.relative_to(ROOT).as_posix(): sha(p) for p in files}
    if (ROOT / ".git").exists():
        info["commit"] = run(ROOT, "git", "rev-parse", "HEAD").strip()
        info["dirty"] = bool(run(ROOT, "git", "status", "--porcelain", "--", "scripts", "plugin.json",
                                  "examples", "repro").strip())
    return info


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, help="also check a trusted local LeanRein repository")
    p.add_argument("--revision", help="LeanRein HEAD or full commit SHA (default: #19 pin)")
    sdk = p.add_mutually_exclusive_group()
    sdk.add_argument("--sdk", type=Path, default=SDK, help="prepared by setup_go_roundtrip.py")
    sdk.add_argument("--go-lib", type=Path, help="external Go2Lean.olean directory, CLI on PATH")
    p.add_argument("--reference", action="store_true", help="require all 25 pinned Go artifacts")
    p.add_argument("--shared", type=Path, help="require all 12 files from the server's shared.sha256")
    p.add_argument("--out", type=Path, required=True, help="new evidence directory")
    args = p.parse_args()
    if args.reference and (not args.repo or args.revision not in (None, PIN)):
        p.error("--reference needs --repo at the default pinned revision")
    configure(offline=True)
    revision = resolve_revision(args.repo, args.revision)
    lib = args.go_lib.resolve() if args.go_lib else use_sdk(args.sdk.resolve())
    out = args.out.resolve()
    out.mkdir(mode=0o700, parents=True, exist_ok=False)
    tools = toolchain(out, lib)
    report = {"schema": 1, "factory": factory(), "platform": [platform.system(), platform.machine()],
              **tools, "rust_mir": "not_run", "cuda": "not_run"}
    for name in ("roundtrip", "reservation"):
        result = examples.verify(out / name, lib)
        report[name] = result
        print(name, result["native_vectors"], "matched, mutations detected", len(result["mutations"]),
              flush=True)
    files = shared_files(report)
    manifest = out / "shared.sha256"
    manifest.write_text("".join(f"{digest}  {path}\n" for path, digest in files.items()))
    report["shared_sha256"] = sha(manifest)
    if args.shared:
        report["shared_matches"] = check_shared(args.shared.read_text(), files)
    if revision:
        report["leanrein"] = rein.verify(args.repo, revision, lib, out / "leanrein")
        print("LeanRein", revision, "passed, Store restored", flush=True)
    if args.reference:
        expected = json.loads((LOCK / "expected.json").read_text())
        report["reference_matches"] = reference_check(report, expected)
    require(tools == toolchain(out, lib), "toolchain changed during verification")
    if not args.go_lib:
        validate_sdk(args.sdk.resolve())
    require(report["factory"] == factory(), "Factory revision or working tree status changed")
    stages = [report[name] for _, name, _ in STAGES if name in report]
    report["totals"] = {
        "theorems": sum(len(r["axioms"]) for r in stages),
        "native_vectors": sum(r.get("native_vectors", 0) + r.get("budget_vectors", 0)
                              + r.get("authorization_vectors", 0) for r in stages),
        "mutations": sum(len(r["mutations"]) for r in stages),
    }
    report["status"] = "passed"
    path = out / "report.json"
    tmp = out / "report.tmp"
    tmp.write_text(json.dumps(report, indent=2) + "\n")
    tmp.replace(path)
    print("Verified", report["totals"], path, sha(path))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, RuntimeError, subprocess.SubprocessError) as exc:
        sys.exit(f"Go roundtrip failed: {exc}")
