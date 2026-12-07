#!/usr/bin/env python3
"""Deterministic Batched File Reader & All-or-Nothing Multi-File Patcher.

Eliminates multi-turn serial `read_file` / `edit_file` loops while fixing the
two failure modes of ad-hoc shell one-liners:
  1. `slice`: reads multiple `path:start-end[,start2-end2]` ranges in one call
     WITH exact 1-based line numbers so agents never lose line context.
  2. `patch`: applies multi-file, multi-hunk exact replacements ATOMICALLY
     (validates `count == expected_count` for EVERY hunk across ALL files in
     memory before touching disk; if any hunk fails, ZERO files are modified
     and all failures are reported together). Preserves original line endings.
"""
from __future__ import annotations

import argparse
import difflib
import json
import os
import sys
import tempfile
from pathlib import Path


def parse_range_spec(spec: str) -> tuple[Path, list[tuple[int, int]]]:
    """Parse 'path/to/file.rs:10-30,100-125' or 'path/to/file.rs' (full file)."""
    if ":" not in spec:
        return Path(spec), []
    path_part, range_part = spec.rsplit(":", 1)
    if not range_part or not all(c.isdigit() or c in "-," for c in range_part):
        return Path(spec), []
    ranges: list[tuple[int, int]] = []
    for chunk in range_part.split(","):
        chunk = chunk.strip()
        if not chunk:
            continue
        if "-" in chunk:
            s_str, e_str = chunk.split("-", 1)
            start = max(1, int(s_str))
            end = max(start, int(e_str))
        else:
            start = end = max(1, int(chunk))
        ranges.append((start, end))
    return Path(path_part), ranges


def slice_files(specs: list[str]) -> str:
    """Return formatted line-numbered excerpts for multiple file:range specs."""
    blocks: list[str] = []
    for spec in specs:
        fp, ranges = parse_range_spec(spec)
        if not fp.is_file():
            raise FileNotFoundError(f"File not found: {fp}")
        with fp.open("r", encoding="utf-8", errors="replace", newline="") as f:
            lines = f.read().splitlines()
        total = len(lines)
        if not ranges:
            ranges = [(1, total)] if total > 0 else []
        blocks.append(f"=== {fp} (total {total} lines) ===")
        for idx, (start, end) in enumerate(ranges):
            if idx > 0:
                blocks.append("  ...")
            s = max(1, start)
            e = min(total, end)
            width = len(str(max(e, 1)))
            for lineno in range(s, e + 1):
                blocks.append(f"{lineno:>{width}} | {lines[lineno - 1]}")
    return "\n".join(blocks)


def apply_atomic_patch(spec_data: dict | list, dry_run: bool = False) -> dict:
    """Validate all replacements across all files before writing any file.

    Accepted JSON schema (either top-level list or {"edits": [...]}):
      [
        {
          "path": "src/a.rs",
          "replacements": [
            {"old": "foo()", "new": "bar()", "count": 1}
          ]
        }
      ]
    `count` defaults to 1; set `"count": 0` (or `"allow_multiple": true`) to
    replace all occurrences when >= 1 match exists.
    """
    entries = spec_data["edits"] if isinstance(spec_data, dict) else spec_data
    if not isinstance(entries, list) or not entries:
        raise ValueError("Patch spec must be a non-empty list of file edit objects.")

    staged: dict[Path, str] = {}
    originals: dict[Path, str] = {}
    errors: list[str] = []
    hunks_applied = 0

    for entry in entries:
        fp = Path(entry["path"])
        if fp not in staged:
            if not fp.is_file():
                errors.append(f"{fp}: file does not exist")
                continue
            with fp.open("r", encoding="utf-8", newline="") as f:
                content = f.read()
            originals[fp] = content
            staged[fp] = content

        cur = staged[fp]
        for h_idx, rep in enumerate(entry.get("replacements", [])):
            old = rep["old"]
            new = rep["new"]
            allow_multi = bool(rep.get("allow_multiple", False)) or (rep.get("count") == 0)
            expected = int(rep.get("count", 1))
            actual = cur.count(old)
            preview = repr(old[:72])

            if allow_multi:
                if actual < 1:
                    errors.append(f"{fp} [hunk #{h_idx + 1}]: expected >=1 match, found 0 for {preview}")
                    continue
                cur = cur.replace(old, new)
                hunks_applied += actual
            else:
                if actual != expected:
                    errors.append(
                        f"{fp} [hunk #{h_idx + 1}]: expected count={expected}, found {actual} for {preview}"
                    )
                    continue
                cur = cur.replace(old, new, expected)
                hunks_applied += expected
        staged[fp] = cur

    if errors:
        return {
            "status": "FAIL",
            "files_modified": 0,
            "hunks_applied": 0,
            "errors": errors,
        }

    diffs: list[str] = []
    modified_files: list[str] = []
    for fp, new_text in staged.items():
        old_text = originals[fp]
        if new_text == old_text:
            continue
        modified_files.append(str(fp))
        if dry_run:
            diff_lines = difflib.unified_diff(
                old_text.splitlines(keepends=True),
                new_text.splitlines(keepends=True),
                fromfile=f"a/{fp}",
                tofile=f"b/{fp}",
            )
            diffs.append("".join(diff_lines))
        else:
            st = fp.stat()
            fd, tmp_name = tempfile.mkstemp(dir=str(fp.parent), prefix=f".{fp.name}.tmp.")
            try:
                with os.fdopen(fd, "w", encoding="utf-8", newline="") as tf:
                    tf.write(new_text)
                os.chmod(tmp_name, st.st_mode)
                os.replace(tmp_name, fp)
            except Exception:
                if os.path.exists(tmp_name):
                    os.unlink(tmp_name)
                raise

    return {
        "status": "PASS",
        "dry_run": dry_run,
        "files_modified": len(modified_files),
        "modified_paths": modified_files,
        "hunks_applied": hunks_applied,
        "diff": "".join(diffs) if dry_run else "",
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Deterministic batched slice reader and atomic multi-file patcher.")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_slice = sub.add_parser("slice", help="Read multiple file:start-end[,s2-e2] ranges with line numbers in one shot")
    p_slice.add_argument("specs", nargs="+", help="e.g. src/a.rs:10-40,90-110 src/b.rs:1-30")

    p_patch = sub.add_parser("patch", help="Atomically apply multi-file exact replacements from JSON (stdin or --spec)")
    p_patch.add_argument("--spec", default="-", help="Path to JSON patch spec, or '-' for stdin (default)")
    p_patch.add_argument("--dry-run", action="store_true", help="Validate and print unified diff without writing")
    p_patch.add_argument("--json", action="store_true", help="Emit machine-readable JSON result")

    args = parser.parse_args()

    if args.cmd == "slice":
        try:
            print(slice_files(args.specs))
            return 0
        except Exception as exc:
            print(f"SLICE ERROR: {exc}", file=sys.stderr)
            return 1

    if args.cmd == "patch":
        raw = sys.stdin.read() if args.spec == "-" else Path(args.spec).read_text(encoding="utf-8")
        res = apply_atomic_patch(json.loads(raw), dry_run=args.dry_run)
        if args.json:
            print(json.dumps(res, ensure_ascii=False, indent=2))
        else:
            if res["status"] == "PASS":
                mode = "DRY-RUN PASS" if args.dry_run else "PATCH PASS"
                print(f"{mode}: {res['files_modified']} files, {res['hunks_applied']} hunks")
                if args.dry_run and res["diff"]:
                    print(res["diff"], end="")
            else:
                print(f"PATCH ABORTED (0 files modified, {len(res['errors'])} errors):", file=sys.stderr)
                for err in res["errors"]:
                    print(f"  - {err}", file=sys.stderr)
        return 0 if res["status"] == "PASS" else 1

    return 1


if __name__ == "__main__":
    sys.exit(main())
