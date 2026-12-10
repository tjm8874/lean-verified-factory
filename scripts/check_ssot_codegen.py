#!/usr/bin/env python3
"""Gate 2 — Single-Location Lean 4 SSOT IR Codegen & No-Duplicate Guard.

Enforces the invariant that domain state machines, closed enums, and cliff
constants have EXACTLY ONE source of truth in a Lean 4 IR module, and all
downstream targets (generated Lean types, Go/Rust/CUDA code, SQL DDL/triggers,
JSON contracts) are derived one-way with zero drift and zero handwritten
duplicates.

Exit codes:
  0 — PASS (single Lean SSOT, balanced generated regions, zero duplicates, zero regen drift)
  1 — FAIL (missing Lean IR, tampered/unbalanced generated region, duplicate literal, or regen drift)
"""
from __future__ import annotations

import argparse
import fnmatch
import json
import re
import subprocess
import sys
import tomllib
from pathlib import Path
from typing import Any


def _matches_any(rel_posix: str, globs: list[str]) -> bool:
    return any(fnmatch.fnmatch(rel_posix, pat) for pat in globs)


def _strip_line_comment(line: str, suffix: str) -> str:
    """Remove trailing line comment for common languages while preserving string literals."""
    markers = ("--",) if suffix in {".sql", ".lean"} else ("//",) if suffix in {".go", ".rs", ".c", ".cu", ".cuh", ".h", ".ts", ".js"} else ("#",) if suffix in {".py", ".sh", ".toml", ".yaml", ".yml"} else ()
    if not markers:
        return line
    in_sq = False
    in_dq = False
    escaped = False
    i = 0
    n = len(line)
    while i < n:
        ch = line[i]
        if escaped:
            escaped = False
            i += 1
            continue
        if ch == "\\" and (in_dq or in_sq):
            escaped = True
            i += 1
            continue
        if ch == '"' and not in_sq:
            in_dq = not in_dq
        elif ch == "'" and not in_dq:
            in_sq = not in_sq
        elif not in_sq and not in_dq:
            for m in markers:
                if line.startswith(m, i):
                    return line[:i]
        i += 1
    return line


def _region_line_ranges(text: str, regions: list[dict[str, str]]) -> list[tuple[int, int]]:
    """Return 1-based inclusive line ranges covered by marked generated regions."""
    lines = text.splitlines()
    ranges: list[tuple[int, int]] = []
    for reg in regions:
        begin_m = reg["begin_marker"]
        end_m = reg["end_marker"]
        start_idx = None
        for idx, line in enumerate(lines, start=1):
            if begin_m in line and start_idx is None:
                start_idx = idx
            elif end_m in line and start_idx is not None:
                ranges.append((start_idx, idx))
                start_idx = None
    return ranges


def check_ssot_manifest(
    manifest_path: Path,
    repo_root: Path,
    run_codegen: bool = True,
) -> dict[str, Any]:
    """Validate Lean 4 SSOT IR, generated markers/regions, duplicate literals, and regen drift."""
    data = tomllib.loads(manifest_path.read_text(encoding="utf-8"))
    ssot = data.get("ssot", {})
    findings: list[dict[str, Any]] = []

    # 1. Single-location Lean 4 IR root
    lean_ir_root = ssot.get("lean_ir_root", "").strip()
    if not lean_ir_root:
        findings.append({"rule": "missing_lean_ir_root", "detail": "ssot.lean_ir_root must be declared"})
    else:
        if not lean_ir_root.endswith(".lean"):
            findings.append({
                "rule": "non_lean_ssot_root",
                "file": lean_ir_root,
                "detail": "SSOT root must be a Lean 4 (.lean) module",
            })
        ir_path = repo_root / lean_ir_root
        if not ir_path.is_file():
            findings.append({
                "rule": "lean_ir_not_found",
                "file": lean_ir_root,
                "detail": f"Declared Lean IR file does not exist: {lean_ir_root}",
            })

    generated_files: list[str] = list(ssot.get("generated_files", []))
    header_marker: str = ssot.get("header_marker", "GENERATED")
    generated_regions: list[dict[str, str]] = list(data.get("generated_region", []))

    # 2. Optional regeneration zero-drift check
    codegen_cmd = ssot.get("codegen_cmd", "").strip()
    checked_targets = sorted(set(generated_files + [r["file"] for r in generated_regions if "file" in r]))
    if run_codegen and codegen_cmd:
        proc = subprocess.run(
            codegen_cmd,
            shell=True,
            cwd=repo_root,
            capture_output=True,
            text=True,
            timeout=300,
        )
        if proc.returncode != 0:
            findings.append({
                "rule": "codegen_failed",
                "cmd": codegen_cmd,
                "returncode": proc.returncode,
                "detail": (proc.stderr or proc.stdout).strip()[:400],
            })
        elif checked_targets:
            diff_proc = subprocess.run(
                ["git", "diff", "--exit-code", "--", *checked_targets],
                cwd=repo_root,
                capture_output=True,
                text=True,
                timeout=60,
            )
            if diff_proc.returncode != 0:
                findings.append({
                    "rule": "codegen_drift",
                    "files": checked_targets,
                    "detail": "Regenerating from Lean SSOT IR produced uncommitted diff",
                })

    # 3. Generated file existence & header marker check
    for rel in generated_files:
        p = repo_root / rel
        if not p.is_file():
            findings.append({
                "rule": "missing_generated_file",
                "file": rel,
                "detail": f"Declared generated artifact missing: {rel}",
            })
            continue
        head_text = "\n".join(p.read_text(encoding="utf-8", errors="replace").splitlines()[:15])
        if header_marker and header_marker not in head_text:
            findings.append({
                "rule": "missing_generated_header",
                "file": rel,
                "detail": f"Expected generated marker '{header_marker}' in first 15 lines",
            })

    # 4. Marked generated region integrity check (e.g., SQL triggers inside db/schema.sql)
    regions_by_file: dict[str, list[dict[str, str]]] = {}
    for reg in generated_regions:
        rel = reg.get("file", "")
        begin_m = reg.get("begin_marker", "")
        end_m = reg.get("end_marker", "")
        regions_by_file.setdefault(rel, []).append(reg)
        p = repo_root / rel
        if not p.is_file():
            findings.append({
                "rule": "missing_region_file",
                "file": rel,
                "detail": f"Declared generated_region file missing: {rel}",
            })
            continue
        text = p.read_text(encoding="utf-8", errors="replace")
        b_count = text.count(begin_m)
        e_count = text.count(end_m)
        if b_count != 1 or e_count != 1:
            findings.append({
                "rule": "unbalanced_generated_region",
                "file": rel,
                "detail": f"Expected 1 begin/end marker pair ({begin_m!r}/{end_m!r}), found {b_count}/{e_count}",
            })
            continue
        b_idx = text.index(begin_m)
        e_idx = text.index(end_m)
        if e_idx <= b_idx:
            findings.append({
                "rule": "inverted_generated_region",
                "file": rel,
                "detail": f"End marker appears before begin marker in {rel}",
            })
            continue
        body = text[b_idx + len(begin_m) : e_idx].strip()
        if not body:
            findings.append({
                "rule": "empty_generated_region",
                "file": rel,
                "detail": f"Generated region {begin_m!r}..{end_m!r} is empty",
            })

    # 5. Forbid handwritten duplicates outside Lean IR and generated artifacts
    exempt_files = {Path(lean_ir_root).as_posix()} | {Path(f).as_posix() for f in generated_files}
    for rule_cfg in data.get("forbid_handwritten", []):
        rule_id = rule_cfg.get("id", "handwritten_duplicate")
        include_globs: list[str] = list(rule_cfg.get("include_globs", []))
        exclude_globs: list[str] = list(rule_cfg.get("exclude_globs", []))
        literals: list[str] = list(rule_cfg.get("literals", []))
        patterns: list[str] = list(rule_cfg.get("patterns", []))
        compiled_patterns = [re.compile(pat) for pat in patterns]

        for path in sorted(repo_root.rglob("*")):
            if not path.is_file():
                continue
            rel = path.relative_to(repo_root).as_posix()
            if rel in exempt_files or rel.startswith(".git/"):
                continue
            if include_globs and not _matches_any(rel, include_globs):
                continue
            if exclude_globs and _matches_any(rel, exclude_globs):
                continue
            text = path.read_text(encoding="utf-8", errors="replace")
            skip_ranges = _region_line_ranges(text, regions_by_file.get(rel, []))
            for lineno, raw_line in enumerate(text.splitlines(), start=1):
                if any(lo <= lineno <= hi for lo, hi in skip_ranges):
                    continue
                code_line = _strip_line_comment(raw_line, path.suffix.lower())
                for lit in literals:
                    if lit in code_line:
                        findings.append({
                            "rule": rule_id,
                            "file": rel,
                            "line": lineno,
                            "match": lit,
                            "detail": f"Handwritten duplicate literal {lit!r} outside Lean SSOT IR / generated files",
                        })
                for rx in compiled_patterns:
                    m = rx.search(code_line)
                    if m:
                        findings.append({
                            "rule": rule_id,
                            "file": rel,
                            "line": lineno,
                            "match": m.group(0),
                            "detail": f"Handwritten duplicate pattern {rx.pattern!r} outside Lean SSOT IR / generated files",
                        })

    return {
        "status": "PASS" if not findings else "FAIL",
        "lean_ir_root": lean_ir_root,
        "generated_files_checked": len(generated_files),
        "generated_regions_checked": len(generated_regions),
        "findings": findings,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Gate 2: Single-Location Lean 4 SSOT IR Codegen Guard")
    ap.add_argument("--manifest", required=True, type=Path, help="Path to ssot_codegen.toml manifest")
    ap.add_argument("--repo-root", type=Path, default=Path("."), help="Repository root directory")
    ap.add_argument("--skip-codegen", action="store_true", help="Skip executing codegen_cmd & git diff check")
    ap.add_argument("--json", action="store_true", help="Emit JSON report")
    args = ap.parse_args(argv)

    result = check_ssot_manifest(
        manifest_path=args.manifest,
        repo_root=args.repo_root.resolve(),
        run_codegen=not args.skip_codegen,
    )
    if args.json:
        print(json.dumps(result, indent=2))
    else:
        print(
            f"SSOT Codegen Guard: {result['status']} "
            f"(lean_ir={result['lean_ir_root']}, "
            f"files={result['generated_files_checked']}, "
            f"regions={result['generated_regions_checked']}, "
            f"findings={len(result['findings'])})"
        )
        for f in result["findings"]:
            loc = f"{f.get('file', '')}:{f['line']}" if "line" in f else f.get("file", "")
            print(f"  [{f['rule']}] {loc} {f['detail']}")
    return 0 if result["status"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
