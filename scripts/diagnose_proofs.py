#!/usr/bin/env python3
"""Report proof-local candidates from an existing Lake log. Never run or rewrite its project."""

import argparse
import json
import sys
import tempfile
from pathlib import Path

from proof_boundary import checked_changes
from proof_diagnostics import diagnose
from requirement_data import encoded, pinned_json, require, write_new

LABELS = {
    "source_not_found_or_unparseable": "対応するファイルまたは構文木を取得できません。",
    "invalid_position": "記録された位置はソースの範囲外です。",
    "outside_proof": "指摘された位置は対象の証明の外です。",
    "missing_ambiguous_or_changed_statement_lock": "一致する命題ロックを一意に確認できません。",
    "unknown_failure": "分類できないエラーです。",
    "no_safe_local_range": "他の中間証明に触れずに変更できる範囲を特定できません。",
}


def markdown(report):
    rows = report["findings"]
    lines = [
        "# Lean の証明診断",
        "",
        f"ビルド終了値は {report['build_exit_code']} です。指摘は{len(rows)}件です。",
        "元のファイルは変更していません。行は1から、列は0から数えます。変更候補は UTF-8 の開始位置を含み、終了位置を含みません。",
        "",
    ]
    for row in rows:
        lines.extend([f"## {row['kind']}（{row['severity']}）", ""])
        details = []
        for key, title in (
            ("file", "ファイル"),
            ("line", "行"),
            ("column", "列"),
            ("declaration", "宣言"),
            ("goal", "目標"),
            ("actual", "実際の型"),
            ("expected", "期待型"),
            ("reason", "根拠"),
            ("inventory_reason", "構文解析"),
            ("suggestion", "次の確認"),
            ("evidence", "診断・証明"),
        ):
            value = row.get(key)
            if value is not None:
                details += [f"【{title}】", str(value)]
        if row.get("witness"):
            details += [
                "【比較した入力と判定】",
                json.dumps(row["witness"], ensure_ascii=False, sort_keys=True),
            ]
        if row["editable"]:
            region = row["editable"]
            details += [
                "【変更候補】",
                f"{region['scope']} [{region['start']}, {region['end']}) bytes",
            ]
        else:
            details += [
                "【変更候補なし】",
                LABELS.get(row.get("blocked"), "証明を変更する対象ではありません。"),
            ]
        # All log text is data. Even a literal code fence in a diagnostic stays inside the block.
        data = "\n".join(details)
        fence = "```"
        while fence in data:
            fence += "`"
        lines.extend([fence + "text", data, fence, ""])
    return "\n".join(lines)


def analyze(args):
    require((args.locks is None) == (args.locks_sha256 is None), "incomplete lock pin")
    require(
        len({x is None for x in (args.delta, args.delta_sha256, args.basis_sha256)})
        == 1,
        "incomplete change evidence",
    )
    locks = pinned_json(args.locks, args.locks_sha256) if args.locks else None
    report = diagnose(args.root, args.log.read_bytes().decode(), args.exit_code, locks)
    report["locks_sha256"] = args.locks_sha256
    if args.delta:
        changes = checked_changes(
            args.delta,
            args.delta_sha256,
            args.basis_sha256,
            report["sources"].get("Design.lean"),
        )
        report["findings"].extend(changes)
        report["delta_sha256"] = args.delta_sha256
        report["basis_sha256"] = args.basis_sha256
    report["requires_review"] = any(
        item["severity"] == "human_review" for item in report["findings"]
    )
    report["exit_code"] = (
        1
        if args.exit_code or report["requires_review"]
        else 2
        if report["inventory"] == "unavailable"
        else 0
    )
    require(not args.out.exists() and not args.out.is_symlink(), "output exists")
    with tempfile.TemporaryDirectory(dir=args.out.parent, prefix=".diagnosis-") as tmp:
        target = Path(tmp)
        write_new(target / "report.json", encoded(report))
        write_new(target / "report.md", markdown(report).encode())
        target.rename(args.out)
    return report


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--root",
        type=Path,
        required=True,
        help="snapshot of the exact sources used by Lake",
    )
    p.add_argument(
        "--log",
        type=Path,
        required=True,
        help="captured stdout and stderr from lake build",
    )
    p.add_argument(
        "--exit-code", type=int, required=True, help="lake build exit status"
    )
    p.add_argument(
        "--locks", type=Path, help="approved theorem_locks.v1 file with file paths"
    )
    p.add_argument("--locks-sha256", help="independent digest of the approved locks")
    p.add_argument(
        "--delta",
        type=Path,
        help="trusted #31 output with Delta.json, Delta.lean and Design.lean",
    )
    p.add_argument("--delta-sha256", help="trusted job's digest of Delta.json")
    p.add_argument("--basis-sha256", help="independent approval baseline digest")
    p.add_argument(
        "--out", type=Path, required=True, help="new private output directory"
    )
    args = p.parse_args()
    try:
        report = analyze(args)
    except (
        OSError,
        ValueError,
        KeyError,
        TypeError,
        IndexError,
        AttributeError,
        RecursionError,
    ):
        print(
            "Diagnosis rejected. Check the build snapshot, status, pins and output path.",
            file=sys.stderr,
        )
        return 2
    print(
        f"Diagnostics: {len(report['findings'])} | Build: {report['build_exit_code']} | Review: {report['requires_review']}"
    )
    return report["exit_code"]


if __name__ == "__main__":
    sys.exit(main())
