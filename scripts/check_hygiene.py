#!/usr/bin/env python3
"""Deterministic repository & draft hygiene checker (Gate 2 / Gate 5).

Scans text files for leaked local paths, private IPs, raw GPU UUIDs,
common secret tokens, and optionally flags oversized tracked binaries.
Exits 0 on clean pass, 1 on any violation.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import sys
from pathlib import Path

DEFAULT_PATTERNS: list[tuple[str, re.Pattern[str]]] = [
    ("local_home_path", re.compile(r"(/Users/[A-Za-z0-9._-]+/|/home/[A-Za-z0-9._-]+/|C:\\\\Users\\\\[A-Za-z0-9._-]+\\\\)")),
    ("private_ipv4", re.compile(r"\b(?:10\.\d{1,3}\.\d{1,3}\.\d{1,3}|192\.168\.\d{1,3}\.\d{1,3}|172\.(?:1[6-9]|2\d|3[01])\.\d{1,3}\.\d{1,3})\b")),
    ("gpu_uuid", re.compile(r"GPU-[0-9a-fA-F]{8}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{4}-[0-9a-fA-F]{12}")),
    ("github_pat", re.compile(r"\b(?:ghp|gho|ghu|ghs|ghr)_[A-Za-z0-9]{30,}\b")),
    ("openai_or_api_sk", re.compile(r"\bsk-[A-Za-z0-9_-]{24,}\b")),
    ("private_key_header", re.compile(r"-----BEGIN (?:RSA |EC |OPENSSH )?PRIVATE KEY-----")),
]
UNPINNED_GH_ACTION_RE = re.compile(r"^\s*-?\s*uses:\s*([^\s#]+)")
PINNED_SHA_RE = re.compile(r"@[0-9a-fA-F]{40}$")

SKIP_DIRS = {".git", "target", "node_modules", ".lake", "__pycache__", ".venv", "venv"}
TEXT_EXTS = {
    ".md", ".txt", ".py", ".sh", ".rs", ".cu", ".cuh", ".c", ".h", ".cpp", ".hpp",
    ".lean", ".toml", ".json", ".yaml", ".yml", ".js", ".ts", ".tsx", ".go", ".zig",
}


def scan_path(root: Path, max_file_kib: int, extra_patterns: list[tuple[str, re.Pattern[str]]]) -> list[dict]:
    findings: list[dict] = []
    patterns = DEFAULT_PATTERNS + extra_patterns

    files = [root] if root.is_file() else []
    if root.is_dir():
        for dirpath, dirnames, filenames in os.walk(root):
            dirnames[:] = [d for d in dirnames if d not in SKIP_DIRS]
            for fn in filenames:
                files.append(Path(dirpath) / fn)

    for fp in files:
        try:
            size_bytes = fp.stat().st_size
        except OSError:
            continue
        if max_file_kib > 0 and size_bytes > max_file_kib * 1024:
            findings.append({
                "file": str(fp),
                "rule": "oversized_file",
                "detail": f"{size_bytes / 1024:.1f} KiB > {max_file_kib} KiB",
            })
        if fp.suffix.lower() not in TEXT_EXTS and not root.is_file():
            continue
        try:
            text = fp.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        is_gh_workflow = ".github" in fp.parts and "workflows" in fp.parts and fp.suffix.lower() in {".yml", ".yaml"}
        for lineno, line in enumerate(text.splitlines(), 1):
            if "hygiene:allow" in line:
                continue
            if is_gh_workflow:
                m_act = UNPINNED_GH_ACTION_RE.match(line)
                if m_act:
                    target = m_act.group(1).strip("'\"")
                    if not target.startswith("./") and not target.startswith("docker://") and not PINNED_SHA_RE.search(target):
                        findings.append({
                            "file": str(fp),
                            "line": lineno,
                            "rule": "unpinned_github_action",
                            "detail": f"Action '{target}' must be pinned to a 40-char commit SHA",
                        })
            for rule_name, regex in patterns:
                if regex.search(line):
                    findings.append({
                        "file": str(fp),
                        "line": lineno,
                        "rule": rule_name,
                        "detail": line.strip()[:120],
                    })
    return findings


def main() -> int:
    parser = argparse.ArgumentParser(description="Deterministic hygiene gate.")
    parser.add_argument("paths", nargs="+", help="Files or directories to scan")
    parser.add_argument("--max-file-kib", type=int, default=512, help="Max file size in KiB (0 disables)")
    parser.add_argument("--forbid-regex", action="append", default=[], help="Additional forbidden regex")
    parser.add_argument("--json", action="store_true", help="Emit machine-readable JSON")
    args = parser.parse_args()

    extra = [(f"custom_{i}", re.compile(p)) for i, p in enumerate(args.forbid_regex)]
    all_findings: list[dict] = []
    for p in args.paths:
        all_findings.extend(scan_path(Path(p), args.max_file_kib, extra))

    result = {"status": "PASS" if not all_findings else "FAIL", "violations": len(all_findings), "findings": all_findings}
    if args.json:
        print(json.dumps(result, ensure_ascii=False, indent=2))
    else:
        if not all_findings:
            print("HYGIENE PASS (0 violations)")
        else:
            print(f"HYGIENE FAIL ({len(all_findings)} violations):")
            for f in all_findings[:30]:
                loc = f"{f['file']}:{f['line']}" if "line" in f else f["file"]
                print(f"  [{f['rule']}] {loc} -> {f['detail']}")
    return 0 if not all_findings else 1


if __name__ == "__main__":
    sys.exit(main())
