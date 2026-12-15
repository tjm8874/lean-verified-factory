#!/usr/bin/env python3
"""Lean 4 Whole-Workspace Axiom & Proof Integrity Audit (Gate 1).

Two-layer deterministic audit:
  1. Lexical scan (always runs):
     - `sorry` or `admit` (forbidden everywhere)
     - `axiom` declarations with ANY modifiers/attributes (`protected`, `private`,
       `noncomputable`, `unsafe`, `@[simp]`, etc.) outside path-pinned allowlist
     - `native_decide`, `bv_decide` (trust-base expansion via compiler/SAT)
     - `@[implemented_by ...]` and `@[extern ...]` (runtime vs kernel split)
  2. Environment-level `collectAxioms` audit (`--env-check`, or auto via `check_all_gates.sh`):
     - Runs `lake env lean --stdin` over compiled `.olean` modules and checks EVERY
       declaration's `Lean.collectAxioms` against ONLY the 3 standard axioms:
       `propext`, `Quot.sound`, `Classical.choice`.
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

SORRY_RE = re.compile(r"\b(?:sorry|admit)\b")
# Matches `axiom <name>` even when preceded by attributes (`@[...]`) or modifiers
# (`private`, `protected`, `noncomputable`, `unsafe`, `scoped`, `local`).
AXIOM_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|scoped|local)\s+)*axiom\s+([A-Za-z0-9_.']+)"
)
NATIVE_DECIDE_RE = re.compile(r"\bnative_decide\b")
BV_DECIDE_RE = re.compile(r"\bbv_decide\b")
IMPLEMENTED_BY_RE = re.compile(r"@\[[^\]]*\bimplemented_by\b[^\]]*\]")
EXTERN_RE = re.compile(r"@\[[^\]]*\bextern\b[^\]]*\]")

STANDARD_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}

ENV_AUDIT_LEAN_TEMPLATE = """import Lean
{imports}

open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let allowed : Std.HashSet Name := Std.HashSet.ofList [`propext, `Quot.sound, `Classical.choice]
  let mut bad : Array String := #[]
  let mut checked := 0
  -- Stage 2 contains only declarations added in stdin. Audit the imported .oleans.
  for mod in #[{module_names}] do
    let some idx := env.getModuleIdx? mod | throwError "Missing module {{mod}}"
    for declName in env.header.moduleData[idx.toNat]!.constNames do
      checked := checked + 1
      for ax in (← collectAxioms declName) do
        if !allowed.contains ax then
          bad := bad.push s!"{{declName}}::{{ax}}"
  if bad.isEmpty then
    IO.println s!"ENV_AXIOM_AUDIT_PASS:{{checked}}"
  else
    IO.println s!"ENV_AXIOM_AUDIT_FAIL:{{checked}}"
    for item in bad do
      IO.println s!"ENV_AXIOM_VIOLATION:{{item}}"
    throwError "Found {{bad.size}} unapproved axiom dependencies"
"""


def strip_lean_comments(text: str, *, preserve_columns: bool = False) -> list[tuple[int, str]]:
    """Strip `--` line comments and nested `/- ... -/` block comments while preserving line numbers."""
    out: list[tuple[int, str]] = []
    depth = 0
    for lineno, raw in enumerate(text.splitlines(), 1):
        i = 0
        n = len(raw)
        buf: list[str] = []
        while i < n:
            if depth == 0 and raw[i:i + 2] == "--":
                if preserve_columns:
                    buf.append(" " * (n - i))
                break
            if raw[i:i + 2] == "/-":
                if preserve_columns:
                    buf.append("  ")
                depth += 1
                i += 2
                continue
            if depth > 0 and raw[i:i + 2] == "-/":
                if preserve_columns:
                    buf.append("  ")
                depth -= 1
                i += 2
                continue
            if depth == 0:
                buf.append(raw[i])
            elif preserve_columns:
                buf.append(" ")
            i += 1
        out.append((lineno, "".join(buf)))
    return out


def _normalize_rel(p: str) -> str:
    return Path(p).as_posix().lstrip("./")


def audit_lean_dir(
    root: Path,
    allowed_axiom_paths: set[str],
    allow_native_decide: bool = False,
    allow_bv_decide: bool = False,
    allow_implemented_by: bool = False,
    allow_extern: bool = False,
) -> dict:
    findings: list[dict] = []
    file_count = 0
    norm_allowed = {_normalize_rel(p) for p in allowed_axiom_paths}

    for fp in sorted(root.rglob("*.lean")):
        if ".lake" in fp.parts:
            continue
        file_count += 1
        rel_posix = fp.relative_to(root).as_posix()
        text = fp.read_text(encoding="utf-8", errors="replace")
        clean = strip_lean_comments(text)
        code = "\n".join(line for _, line in clean)
        for m in re.finditer(r"\bset_option\s+(?:«?debug»?\.)?«?(?:skipKernelTC|skipKernelTypeCheck)\b", code):
            findings.append({"file": rel_posix, "line": clean[code.count("\n", 0, m.start())][0],
                             "rule": "kernel_bypass", "detail": m.group()})
        for lineno, line in clean:
            if SORRY_RE.search(line):
                findings.append({"file": rel_posix, "line": lineno, "rule": "sorry_or_admit", "detail": line.strip()[:120]})
            m = AXIOM_RE.match(line)
            if m and rel_posix not in norm_allowed:
                findings.append({"file": rel_posix, "line": lineno, "rule": "unapproved_axiom", "detail": m.group(1)})
            if not allow_native_decide and NATIVE_DECIDE_RE.search(line):
                findings.append({"file": rel_posix, "line": lineno, "rule": "native_decide", "detail": line.strip()[:120]})
            if not allow_bv_decide and BV_DECIDE_RE.search(line):
                findings.append({"file": rel_posix, "line": lineno, "rule": "bv_decide", "detail": line.strip()[:120]})
            if not allow_implemented_by and IMPLEMENTED_BY_RE.search(line):
                findings.append({"file": rel_posix, "line": lineno, "rule": "implemented_by", "detail": line.strip()[:120]})
            if not allow_extern and EXTERN_RE.search(line):
                findings.append({"file": rel_posix, "line": lineno, "rule": "extern_attr", "detail": line.strip()[:120]})
    return {
        "status": "PASS" if not findings else "FAIL",
        "files_scanned": file_count,
        "violations": len(findings),
        "findings": findings,
    }


def lean_module_names(root: Path, modules: list[str]) -> dict[str, str]:
    """Map selected module names to safe Lean identifiers for imports and name literals."""
    if not modules:
        modules = [
            ".".join(fp.relative_to(root).with_suffix("").parts)
            for fp in sorted(root.rglob("*.lean"))
            if ".lake" not in fp.parts and fp.name != "lakefile.lean"
        ]
    names = {}
    for mod in dict.fromkeys(modules):
        if not mod.isprintable() or "«" in mod or "»" in mod or not all(mod.split(".")):
            raise ValueError(f"Invalid Lean module name: {mod!r}")
        names[mod] = ".".join(f"«{part}»" for part in mod.split("."))
    return names


def run_env_axiom_audit(root: Path, modules: list[str]) -> dict:
    """Run Lean 4 environment-level `collectAxioms` audit across compiled modules."""
    try:
        names = lean_module_names(root, modules).values()
    except ValueError as exc:
        return {"status": "FAIL", "violations": 1,
                "findings": [{"rule": "env_module_name", "detail": str(exc)}]}
    if not names:
        return {"status": "FAIL", "violations": 1, "findings": [{"rule": "env_no_modules", "detail": "No Lean modules found to import"}]}
    script = ENV_AUDIT_LEAN_TEMPLATE.format(
        imports="\n".join(f"import {m}" for m in names),
        module_names=", ".join("`" + m for m in names),
    )
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", "--stdin"],
            input=script,
            check=False,
            cwd=str(root),
            capture_output=True,
            text=True,
            timeout=300,
        )
    except FileNotFoundError:
        return {"status": "FAIL", "violations": 1, "findings": [{"rule": "env_lake_missing", "detail": "`lake` binary not found on PATH"}]}
    except subprocess.TimeoutExpired:
        return {"status": "FAIL", "violations": 1, "findings": [{"rule": "env_timeout", "detail": "lake env lean timed out"}]}

    findings: list[dict] = []
    for line in (proc.stdout + "\n" + proc.stderr).splitlines():
        if line.startswith("ENV_AXIOM_VIOLATION:"):
            payload = line.split(":", 1)[1].strip()
            findings.append({"rule": "env_unapproved_axiom", "detail": payload})
    counts = re.findall(r"^ENV_AXIOM_AUDIT_(PASS|FAIL):([0-9]{1,12})$", proc.stdout, re.MULTILINE)
    checked = int(counts[0][1]) if len(counts) == 1 else 0
    if proc.returncode != 0 and not findings:
        findings.append({"rule": "env_audit_error", "detail": (proc.stderr or proc.stdout).strip()[:240]})
    if not findings and (not checked or counts[0][0] != "PASS"):
        findings.append({"rule": "env_audit_incomplete", "detail": "Expected a single positive declaration count"})
    return {
        "status": "PASS" if proc.returncode == 0 and not findings else "FAIL",
        "modules_checked": len(names),
        "declarations_checked": checked,
        "violations": len(findings),
        "findings": findings,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Audit Lean 4 modules for sorry, axioms, trust-base escapes, and env collectAxioms.")
    parser.add_argument("spec_dir", help="Root directory containing .lean files")
    parser.add_argument(
        "--allow-axioms-in",
        action="append",
        default=[],
        help="Exact relative paths (under spec_dir) permitted to declare axioms (e.g. Core/Axioms.lean). Bare filenames only match root.",
    )
    parser.add_argument("--allow-native-decide", action="store_true", help="Allow native_decide without failing")
    parser.add_argument("--allow-bv-decide", action="store_true", help="Allow bv_decide without failing")
    parser.add_argument("--allow-implemented-by", action="store_true", help="Allow @[implemented_by] without failing")
    parser.add_argument("--allow-extern", action="store_true", help="Allow @[extern] without failing")
    parser.add_argument("--env-check", action="store_true", help="Also run `lake env lean` collectAxioms audit (only propext/Quot.sound/Classical.choice)")
    parser.add_argument("--module", action="append", default=[], help="Module(s) to import during --env-check (defaults to all .lean modules)")
    parser.add_argument("--json", action="store_true", help="Emit machine-readable JSON")
    args = parser.parse_args()

    root = Path(args.spec_dir)
    if not root.is_dir():
        err = {"status": "FAIL", "violations": 1, "findings": [{"rule": "missing_spec_dir", "detail": f"Spec dir not found: {root}"}]}
        print(json.dumps(err, indent=2) if args.json else f"LEAN AXIOM AUDIT FAIL: Spec dir not found: {root}")
        return 1

    res = audit_lean_dir(
        root,
        set(args.allow_axioms_in),
        allow_native_decide=args.allow_native_decide,
        allow_bv_decide=args.allow_bv_decide,
        allow_implemented_by=args.allow_implemented_by,
        allow_extern=args.allow_extern,
    )
    if args.env_check:
        env_res = run_env_axiom_audit(root, list(args.module))
        res["env_check"] = env_res
        if env_res["status"] != "PASS":
            res["status"] = "FAIL"
            res["violations"] += env_res["violations"]
            res["findings"].extend(env_res["findings"])

    if args.json:
        print(json.dumps(res, ensure_ascii=False, indent=2))
    else:
        if res["status"] == "PASS":
            count = f", {res['env_check']['declarations_checked']} declarations" if args.env_check else ""
            print(f"LEAN AXIOM AUDIT PASS ({res['files_scanned']} files{count}, 0 violations)")
        else:
            print(f"LEAN AXIOM AUDIT FAIL ({res['violations']} violations in {res['files_scanned']} files):")
            for f in res["findings"]:
                loc = f"{f['file']}:{f['line']}" if "file" in f else "env"
                print(f"  [{f['rule']}] {loc} -> {f['detail']}")
    return 0 if res["status"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
