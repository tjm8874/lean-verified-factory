#!/usr/bin/env python3
"""Report proof-local candidates from an existing Lake log. Never run or rewrite its project."""

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

from capture_build import receipt, snapshot
from proof_boundary import checked_changes
from proof_routing import recommendation
from proof_diagnostics import IDENT, diagnose
from requirement_data import digest, encoded, pinned_json, require, write_new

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
        for anchor in row.get("anchors", []):
            details += [
                "【結論の構造が一致する補題・前提の確認が必要】",
                anchor["name"],
                json.dumps(anchor["guards"], ensure_ascii=False),
            ]
        for lemma in row.get("premise_candidates", []):
            details += [
                "【前提候補・適用可能性は未確認】",
                json.dumps(lemma, ensure_ascii=False, sort_keys=True),
            ]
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


def attach_anchors(report, inventory):
    require(
        inventory["schema"] == "factory.clause-inventory.v1"
        and inventory["passed"] is True,
        "expected verified inventory",
    )
    candidates = {}
    for t in inventory["targets"]:
        file = t["module"].replace(".", "/") + ".lean"
        if (
            t["kind"] == "theorem"
            and t["status"] == "PASS"
            and report["sources"].get(file) == t["source_sha256"]
        ):
            key = digest(encoded(t["result"]))
            candidates.setdefault(key, []).append(
                {"name": t["name"], "guards": t["guards"], "fingerprint": key}
            )
    goals, findings = [], []
    for row in report["findings"]:
        goal = row.get("goal") or ""
        if not candidates or not row.get("declaration") or not goal or "\n" in goal:
            continue
        # Do not pass a log fragment to an elaborator or infer types for unknown names.
        context = re.findall(rf"(?m)^((?:{IDENT} )+): Nat$", row["evidence"])
        names = set(" ".join(context).split()).intersection(re.findall(IDENT, goal))
        if len(names) == 1 and len(goal) <= 1024:
            goals.append([names.pop(), goal])
            findings.append(row)
    if not goals:
        return
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "goals.json"
        write_new(path, encoded(goals))
        env = dict(os.environ, FACTORY_GOAL_INPUT=str(path))
        env.pop("LEAN_PATH", None)
        helper = Path(__file__).resolve().with_name("clause_inventory.lean")
        proc = subprocess.run(
            ["lean", "--stdin"],
            cwd=tmp,
            env=env,
            timeout=120,
            check=False,
            capture_output=True,
            text=True,
            input=helper.read_text() + "\n#eval ClauseAudit.goals\n",
        )
    require(proc.returncode == 0, "goal parser failed")
    for row, shape in zip(findings, json.loads(proc.stdout), strict=True):
        if shape is not None:
            matches = candidates.get(digest(encoded(shape)), [])
            row["anchors"] = [
                a
                for a in matches
                if a["name"].split(".")[-1] != row["declaration"].split(".")[-1]
            ]


def attach_premises(report, evidence):
    require(
        evidence["schema"] == "factory.joint-audit.v1" and evidence["passed"] is True,
        "expected verified joint plan",
    )
    proofs = evidence["inventory"]["theorems"]
    by_statement = {
        (p["file"], p["label"], p["statement_sha256"]): p
        for p in proofs.values()
    }
    for row in report["findings"]:
        # The target proof can be broken. Only attach advice for the same statement.
        key = (row.get("file"), row.get("declaration"), row.get("statement_sha256"))
        if key in by_statement:
            row["premise_candidates"] = by_statement[key]["candidates"]


def analyze(args):
    require((args.locks is None) == (args.locks_sha256 is None), "incomplete lock pin")
    require(
        len({x is None for x in (args.delta, args.delta_sha256, args.basis_sha256)})
        == 1,
        "incomplete change evidence",
    )
    locks = pinned_json(args.locks, args.locks_sha256) if args.locks else None
    raw = args.log.read_bytes()
    inputs = snapshot(args.root)
    expected = receipt(inputs, raw, args.exit_code)
    require(args.receipt is not None and args.receipt_sha256 and
            digest(expected) == args.receipt_sha256 and args.receipt.read_bytes() == expected,
            "rebuild required: missing or mismatched build receipt")
    report = diagnose(args.root, raw.decode(), args.exit_code, locks)
    require(snapshot(args.root) == inputs and
            all(inputs.get(k) == v for k, v in report["sources"].items()), "build inputs changed")
    report["receipt_sha256"] = args.receipt_sha256
    report["locks_sha256"] = args.locks_sha256
    require(
        (args.clause_inventory is None) == (args.clause_inventory_sha256 is None),
        "incomplete clause inventory pin",
    )
    require(
        (args.joint_report is None) == (args.joint_report_sha256 is None),
        "incomplete joint plan evidence",
    )
    if args.joint_report:
        attach_premises(
            report, pinned_json(args.joint_report, args.joint_report_sha256)
        )
        report["joint_report_sha256"] = args.joint_report_sha256
    if args.clause_inventory:
        attach_anchors(
            report, pinned_json(args.clause_inventory, args.clause_inventory_sha256)
        )
        report["clause_inventory_sha256"] = args.clause_inventory_sha256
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
    for row in report["findings"]:
        if row["severity"] in {"error", "human_review"}:
            row["routing"] = recommendation(row)
            if row["routing"]["cause"] == "non_terminating":
                row["editable"] = None
                row["severity"] = "human_review"
                row["suggestion"] = "実行上限に達しました。時間のかかる証明箇所を確認してください。"
            elif row["routing"]["cause"] == "unverified_numeric":
                row["editable"] = None
                row["severity"] = "human_review"
                row["suggestion"] = "表示だけでは数値の型が分かりません。元の命題と型を確認してください。"
            elif row["routing"]["cause"] in {"counterexample", "decomposition"}:
                row["editable"] = None
                row["severity"] = "human_review"
                row["suggestion"] = "反例または分解の前提を人が確認するまで、修正を保留してください。"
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
    p.add_argument(
        "--clause-inventory", type=Path, help="fresh report from a trusted cycle audit"
    )
    p.add_argument("--joint-report", type=Path, help="trusted compiled joint plan report")
    p.add_argument("--joint-report-sha256", help="independent digest of that report")
    p.add_argument("--clause-inventory-sha256", help="independent digest of the report")
    p.add_argument("--locks-sha256", help="independent digest of the approved locks")
    p.add_argument(
        "--delta",
        type=Path,
        help="trusted #31 output with Delta.json, Delta.lean and Design.lean",
    )
    p.add_argument("--receipt", type=Path, help="capture_build.py receipt")
    p.add_argument("--receipt-sha256", help="digest from the trusted build job")
    p.add_argument("--delta-sha256", help="trusted job's digest of Delta.json")
    p.add_argument("--basis-sha256", help="independent approval baseline digest")
    p.add_argument(
        "--out", type=Path, required=True, help="new private output directory"
    )
    args = p.parse_args()
    try:
        report = analyze(args)
    except (
        subprocess.TimeoutExpired,
        OSError,
        ValueError,
        KeyError,
        TypeError,
        IndexError,
        AttributeError,
        RecursionError,
    ):
        print(
            "Diagnosis rejected. Rebuild with capture_build.py and check the receipt, pins and output path.",
            file=sys.stderr,
        )
        return 2
    print(
        f"Diagnostics: {len(report['findings'])} | Build: {report['build_exit_code']} | Review: {report['requires_review']}"
    )
    return report["exit_code"]


if __name__ == "__main__":
    sys.exit(main())
