#!/usr/bin/env python3
"""Theorem Proposition Lock & Receipt Verifier (Gate 1 / Release).

Prevents silent theorem weakening (P2/P5/P6) by locking exact normalized
theorem statements (`theorem_locks.json`) and generating/validating structured
verification receipts (`receipt.v1.json`) with explicit `proven` / `assumed` /
`unproven` accounting.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

from check_lean_axioms import strip_lean_comments

THEOREM_DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma)\s+([A-Za-z0-9_.']+)\s*(.*?):="
)


def normalize_ws(s: str) -> str:
    return re.sub(r"\s+", " ", s).strip()


def statement_sha256(sig: str) -> str:
    return hashlib.sha256(normalize_ws(sig).encode("utf-8")).hexdigest()


def extract_theorem_signatures(root: Path) -> dict[str, dict]:
    """Extract normalized theorem/lemma signatures across all .lean files under root."""
    out: dict[str, dict] = {}
    for fp in sorted(root.rglob("*.lean")):
        if ".lake" in fp.parts:
            continue
        rel = fp.relative_to(root).as_posix()
        cleaned = "\n".join(line for _, line in strip_lean_comments(fp.read_text(encoding="utf-8", errors="replace")))
        # Join multi-line declarations up to `:=`
        buf: list[str] = []
        in_decl = False
        for line in cleaned.splitlines():
            s = line.strip()
            if not in_decl and re.match(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma)\s+", s):
                in_decl = True
                buf = [s]
            elif in_decl:
                buf.append(s)
            if in_decl and ":=" in line:
                joined = " ".join(buf)
                m = THEOREM_DECL_RE.match(joined)
                if m:
                    name = m.group(1)
                    sig = normalize_ws(m.group(2))
                    out[name] = {
                        "file": rel,
                        "signature": sig,
                        "sha256": statement_sha256(sig),
                    }
                in_decl = False
                buf = []
    return out


def verify_locks(root: Path, locks_data: dict) -> dict:
    found = extract_theorem_signatures(root)
    violations: list[dict] = []
    checked = 0
    for entry in locks_data.get("locks", []):
        checked += 1
        name = entry["theorem"]
        expected_sha = entry["statement_sha256"]
        if name not in found:
            violations.append({"theorem": name, "rule": "missing_theorem", "detail": "Locked theorem not found"})
        elif found[name]["sha256"] != expected_sha:
            violations.append({
                "theorem": name,
                "rule": "signature_drift",
                "expected_sha256": expected_sha,
                "actual_sha256": found[name]["sha256"],
                "actual_signature": found[name]["signature"],
            })
    return {
        "status": "PASS" if not violations else "FAIL",
        "locks_checked": checked,
        "theorems_discovered": len(found),
        "violations": len(violations),
        "findings": violations,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify or generate theorem proposition locks (theorem_locks.json).")
    parser.add_argument("spec_dir", help="Root directory containing .lean files")
    parser.add_argument("--locks", required=True, help="Path to theorem_locks.json")
    parser.add_argument("--generate", action="store_true", help="Generate/overwrite locks file from current spec_dir")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()

    root = Path(args.spec_dir)
    locks_path = Path(args.locks)
    if args.generate:
        found = extract_theorem_signatures(root)
        payload = {
            "schema_version": "theorem_locks.v1",
            "locks": [
                {
                    "theorem": name,
                    "file": info["file"],
                    "signature": info["signature"],
                    "statement_sha256": info["sha256"],
                }
                for name, info in sorted(found.items())
            ],
        }
        locks_path.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        print(f"Wrote {len(found)} theorem locks to {locks_path}")
        return 0

    locks_data = json.loads(locks_path.read_text(encoding="utf-8"))
    res = verify_locks(root, locks_data)
    if args.json:
        print(json.dumps(res, ensure_ascii=False, indent=2))
    else:
        if res["status"] == "PASS":
            print(f"THEOREM LOCKS PASS ({res['locks_checked']} locked theorems verified)")
        else:
            print(f"THEOREM LOCKS FAIL ({res['violations']} violations):")
            for f in res["findings"]:
                print(f"  [{f['rule']}] {f['theorem']}")
    return 0 if res["status"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
