"""Compare an independently checked reference or a previous version with a candidate."""

import json
import re
from pathlib import Path

import book
from cnl import require
from delta_domain import index, reference, search, validate
from delta_proof import classify, prove
from interview import digest, encode, read_json, unique
from kernel import TOOLCHAIN

LABELS = {
    "weaker": "弱化",
    "stronger": "強化",
    "mixed": "許可と拒否の変更が混在",
    "equal": "比較した定義域で一致",
    "changed_unresolved": "差あり、強弱は未確定",
    "incompatible": "比較不能",
    "inconclusive": "未判定",
}
REASONS = {
    "contract": "入出力、単位、名前、質問のいずれかが異なります。",
    "allow_result": "許可を表す値が結果にありません。",
    "missing_rule": "片方の版に要求がありません。",
    "bounds": "この前版の入力に対応する範囲がありません。",
}


def load_basis(a, bundle):
    if not a.basis:
        require(
            not a.basis_sha256 and not a.previous,
            "別途前版を指定するには台帳の基準が必要です",
        )
        return None
    data = a.basis.read_bytes()
    require(
        len(data) <= 1_000_000 and digest(data) == a.basis_sha256,
        "基準の SHA-256 が一致しません",
    )
    return reference(json.loads(data.decode("utf8"), object_pairs_hook=unique), bundle)


def describe(report):
    lines = ["# 許可条件の変更", "", "[候補の設計書](guide.md)　[検査記録](Delta.json)"]
    if report["proof_sha256"]:
        lines[-1] += "　[Lean の証明](Delta.lean)"
    lines.extend(
        [
            "",
            f"両方の版で `{report['allow_result']}` を許可とします。原文の意図は未評価です。",
        ]
    )
    if not report["formal_delta"]:
        lines.append("台帳で確認した基準がないため、前版との差だけを示します。")
    if report["proof_issue"]:
        lines.append(
            f"証明がそろいませんでした（`{report['proof_issue']}`）。未証明の方向は未判定です。"
        )
    for key, heading in (
        ("formal_delta", "台帳で確認した基準との差"),
        ("previous_delta", "前版との差"),
    ):
        if not report[key]:
            continue
        lines.extend(["", "## " + heading])
        for row in report[key]:
            rid = row["id"]
            lines.extend(
                [
                    "",
                    f'<a id="{key}-{rid}"></a>',
                    "",
                    f"### {rid}　{LABELS[row['classification']]}",
                    "",
                ]
            )
            if row.get("reason"):
                lines.append(REASONS[row["reason"]])
                continue
            if row["bounds"]:
                lines.append(
                    "対象の範囲は `"
                    + json.dumps(row["bounds"], ensure_ascii=False)
                    + "` です。範囲外は未検査です。"
                )
            else:
                lines.append("入力は指定した型の全域を対象とします。")
            extent = "全件を探索" if row["exhaustive_search"] else "一部を探索"
            lines.append(f"具体例は {row['tested']:,} 件を調べました（{extent}）。")
            for direction, label in (
                ("added", "新たな許可"),
                ("removed", "新たな拒否"),
            ):
                status = row["directions"][direction]
                if status == "proved_present":
                    obs = row["observations"][direction]
                    args = "、".join(
                        k + "=" + json.dumps(v) for k, v in obs["inputs"].items()
                    )
                    detail = f"`{args}` で `{obs['reference']}` から `{obs['candidate']}` に変わります。"
                elif status == "proved_absent":
                    detail = "該当する入力がないことを証明しました。"
                else:
                    detail = "未判定です。"
                lines.append(f"- {label}　{detail}")
            if key == "formal_delta":
                units = report["trace"]["basis"]["rules"][rid]
                pending = sorted(uid for uid, role in units.items() if role == "caller")
                if pending:
                    lines.append("- 呼び出し側の確認待ち　" + "、".join(pending))
    return ("\n".join(lines) + "\n").encode()


def linked_guide(bundle, report):
    text = book.render(*bundle)
    for spec in bundle[0]["rules"]:
        rid = spec["id"]
        links = [
            f"[{title}](Delta.md#{key}-{rid})"
            for key, title in (
                ("formal_delta", "基準との差"),
                ("previous_delta", "前版との差"),
            )
            if report[key]
        ]
        heading = f"## {rid}　{spec['question']}"
        require(heading in text, "設計書に要求がありません")
        text = text.replace(heading, heading + "\n\n" + "　".join(links), 1)
    return text.encode()


def hashes(bundle):
    return {
        k: bundle[1][k] for k in ("source_sha256", "glossary_sha256", "proof_sha256")
    }


def compare(a, check_dir):
    require(
        re.fullmatch(r"true|false|0|[1-9][0-9]{0,8}", a.allow_result),
        "許可値を確認してください",
    )
    require(1 <= a.max_cases <= 100000, "--max-cases は1〜100000です")
    first = check_dir(a.reference)
    basis = load_basis(a, first)
    candidate = check_dir(a.candidate)
    previous = check_dir(a.previous) if a.previous else None
    pairs = {"formal_delta" if basis else "previous_delta": first}
    if previous:
        pairs["previous_delta"] = previous
    bounds = None
    if a.bounds is not None:
        bounds = read_json(a.bounds)
        validate(bounds, index(first))
    root = Path(__file__).resolve().parent
    tools = {
        p.name: digest(p.read_bytes())
        for p in sorted(root.iterdir())
        if p.suffix in (".py", ".lean")
    }
    report = {
        "schema": "factory.delta.v1",
        "toolchain": TOOLCHAIN,
        "tools_sha256": digest(encode(tools)),
        "allow_result": a.allow_result,
        "max_cases": a.max_cases,
        "trace": {
            "basis": basis,
            "basis_sha256": a.basis_sha256,
            "candidate": hashes(candidate),
            **{key: hashes(b) for key, b in pairs.items()},
        },
        "semantic_review": "not_assessed",
        "caller_evidence": {
            uid: "pending"
            for links in basis["rules"].values()
            for uid, role in links.items()
            if role == "caller"
        }
        if basis
        else None,
        "formal_delta": None,
        "previous_delta": None,
    }
    after = index(candidate)
    jobs = []
    for pair, bundle in pairs.items():
        before = index(bundle)
        results = []
        for rid in sorted(before.keys() | after.keys()):
            if rid not in before or rid not in after:
                row = {
                    "id": rid,
                    "classification": "incompatible",
                    "reason": "missing_rule",
                }
            elif bounds is not None and (
                rid not in bounds
                or set(bounds[rid])
                != {v["name"] for v in before[rid][0]["inputs"] if v["type"] == "Nat"}
            ):
                row = {"id": rid, "classification": "incompatible", "reason": "bounds"}
            else:
                row = search(
                    before[rid],
                    after[rid],
                    a.allow_result,
                    bounds[rid] if bounds else None,
                    a.max_cases,
                )
                if "observations" in row:
                    jobs.append((pair, row, before[rid], after[rid]))
            results.append(row)
        report[pair] = results
    source, verified, issue = prove(jobs, a.allow_result)
    for pair, row, _, _ in jobs:
        classify(pair, row, verified)
    report.update(
        proof_sha256=digest(source) if source else None,
        proof_axioms=verified,
        proof_issue=issue,
    )
    selected = report["formal_delta"] or report["previous_delta"]
    kinds = {row["classification"] for row in selected}
    status = (
        1
        if kinds & {"weaker", "stronger", "mixed", "changed_unresolved"}
        else (0 if kinds == {"equal"} else 2)
    )
    report["exit_code"] = status
    files = {
        "Delta.json": encode(report),
        "Delta.md": describe(report),
        "guide.md": linked_guide(candidate, report),
    }
    if source:
        files["Delta.lean"] = source
    for name, key in (
        ("Design.lean", "source_sha256"),
        ("Equivalence.lean", "proof_sha256"),
    ):
        content = (a.candidate / name).read_bytes()
        require(digest(content) == candidate[1][key], "検査中に候補が変更されました")
        files[name] = content
    return files, status
