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
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma)\s+([\w.']+)\s*(.*?):="
)


def normalize_ws(s: str) -> str:
    return re.sub(r"\s+", " ", s).strip()


def statement_sha256(sig: str) -> str:
    return hashlib.sha256(normalize_ws(sig).encode("utf-8")).hexdigest()


def extract_theorem_signatures(root: Path) -> dict[str, dict]:
    """Extract normalized theorem/lemma signatures across all .lean files under root."""
    out: dict[str, dict] = {}
    for fp in sorted(root.rglob("*.lean")):
        if ".lake" in fp.parts or fp.name == "lakefile.lean":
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
                    if name in out:
                        raise ValueError(f"Ambiguous theorem name in lock inventory: {name}")
                    sig = normalize_ws(m.group(2))
                    out[name] = {
                        "file": rel,
                        "signature": sig,
                        "sha256": statement_sha256(sig),
                    }
                in_decl = False
                buf = []
    return out


def _unique_fields(pairs):
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"Duplicate lock field: {key}")
        obj[key] = value
    return obj


def read_locks(path: Path) -> dict:
    data = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=_unique_fields)
    if not isinstance(data, dict) or not data:
        raise ValueError("Expected a nonempty lock object")
    return data


def _names(values: list) -> set[str]:
    if not values or any(not isinstance(x, str) or not x or x != x.strip() for x in values):
        raise ValueError("Missing or invalid theorem name in locks")
    if len(set(values)) != len(values):
        raise ValueError("Duplicate theorem in locks")
    return set(values)


def _entries(data: dict) -> list[dict]:
    if data.get("schema_version", "theorem_locks.v1") != "theorem_locks.v1" or "theorems" in data:
        raise ValueError("Unknown or ambiguous theorem lock schema")
    entries = data.get("locks")
    if not isinstance(entries, list) or not all(isinstance(e, dict) for e in entries):
        raise ValueError("Expected theorem_locks.v1 locks array")
    _names([e.get("theorem") for e in entries])
    for entry in entries:
        digest = entry.get("statement_sha256")
        if not isinstance(digest, str) or not re.fullmatch(r"[0-9a-f]{64}", digest):
            raise ValueError(f"Invalid statement hash for {entry['theorem']}")
    return entries


def mutation_scope(root: Path, path: Path) -> set[str]:
    """Use the verifier for v1. Older name selectors are for mutation only."""
    data = read_locks(path)
    if "locks" in data or "schema_version" in data:
        result = verify_locks(root, data)
        if result["status"] != "PASS":
            raise ValueError(f"Invalid mutation locks: {result['findings'][0]}")
        return {e["theorem"] for e in data["locks"]}
    if "theorems" in data and len(data) != 1:
        raise ValueError("Ambiguous mutation selector")
    values = data.get("theorems", data)
    if isinstance(values, dict) and all(isinstance(v, str) for v in values.values()):
        return _names(list(values))
    if isinstance(values, list):
        return _names([x.get("name") if isinstance(x, dict) else x for x in values])
    raise ValueError("Unsupported mutation selector")


def invalid_locks(exc: Exception) -> dict:
    return {
        "status": "FAIL", "locks_checked": 0, "theorems_discovered": 0,
        "violations": 1, "findings": [{"theorem": "-", "rule": "invalid_locks", "detail": str(exc)}],
    }


def verify_locks(root: Path, locks_data: dict) -> dict:
    try:
        entries = _entries(locks_data)
        found = extract_theorem_signatures(root)
    except (OSError, ValueError) as exc:
        return invalid_locks(exc)
    violations: list[dict] = []
    checked = 0
    for entry in entries:
        checked += 1
        name = entry["theorem"]
        expected_sha = entry["statement_sha256"]
        if name not in found:
            violations.append({"theorem": name, "rule": "missing_theorem", "detail": "Locked theorem not found"})
        elif "file" in entry and entry["file"] != found[name]["file"]:
            violations.append({"theorem": name, "rule": "file_drift", "detail": found[name]["file"]})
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
        try:
            found = extract_theorem_signatures(root)
            if not found:
                raise ValueError("No lockable theorems found")
        except (OSError, ValueError) as exc:
            print(f"Cannot generate theorem locks: {exc}", file=sys.stderr)
            return 1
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

    try:
        res = verify_locks(root, read_locks(locks_path))
    except (OSError, ValueError) as exc:
        res = invalid_locks(exc)
    if args.json:
        print(json.dumps(res, ensure_ascii=False, indent=2))
    else:
        if res["status"] == "PASS":
            print(f"THEOREM LOCKS PASS ({res['locks_checked']} locked theorems verified)")
        else:
            print(f"THEOREM LOCKS FAIL ({res['violations']} violations):")
            for f in res["findings"]:
                print(f"  [{f['rule']}] {f['theorem']} {f.get('detail', '')}")
    return 0 if res["status"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
