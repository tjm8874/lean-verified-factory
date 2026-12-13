"""Render both Mermaid and Markdown from the decision trees read back from Lean."""

import re

from cnl import action, parse, phrase, read_condition, require
from interview import digest


def format_table(headers, rows):
    def line(fields):
        return "| " + " | ".join(map(str, fields)) + " |"

    return "\n".join(
        [line(headers), line(["---"] * len(headers)), *(line(row) for row in rows)]
    )


def mermaid(body):
    return "```mermaid\n" + body + "\n```"


def diagram(rows, spec):
    lines = ["flowchart TD"]
    results = {}

    def target(t):
        if isinstance(t, int):
            return "Q" + str(t)
        if t not in results:
            results[t] = "A" + str(len(results))
        return results[t]

    for i, (atom, yes, no) in enumerate(rows, 1):
        lines.append(f'  Q{i}("{i}　{phrase(atom, spec)}か")')
        lines += [f"  Q{i} -->|はい| {target(yes)}", f"  Q{i} -->|いいえ| {target(no)}"]
    for code, name in results.items():
        style = {"false": "no", "true": "yes"}.get(code, "result")
        lines.append(f'  {name}["{action(code, spec)}"]:::{style}')
    for kind, bg, fg in [
        ("yes", "#DFF4EC", "#095744"),
        ("no", "#FDE8DE", "#893611"),
        ("result", "#E9F0FA", "#224362"),
    ]:
        if any(":::" + kind in line for line in lines):
            lines.append(f"  classDef {kind} fill:{bg},stroke:{fg},color:{fg}")
    return "\n".join(lines)


def overview(lex):
    lines = ["flowchart TD", f'  T["{lex["title"]}"]']
    topics = {}
    for spec in lex["rules"]:
        topic = spec["topic"]
        if topic not in topics:
            topics[topic] = "S" + str(len(topics) + 1)
            lines.append(f'  T --> {topics[topic]}["{topic}"]')
        name = spec.get("short") or spec["question"]
        lines.append(f'  {topics[topic]} --> R{spec["id"]}["{spec["id"]}　{name}"]')
    return "\n".join(lines)


def location(record, trace):
    path = "Design.lean"
    if trace.get("revision"):
        path = f"https://github.com/tjm8874/LeanRein/blob/{trace['revision']}/spec/LeanRein/LoopGuards.lean"
    return path + f"#L{record['start']}-L{record['end']}"


def readings(trace, subject):
    return "\n".join(
        f"- {r['reading']} [定理]({location(r, trace)})"
        for r in trace["records"].values()
        if r.get("subject") == subject
    )


def cases(spec, record):
    inputs = spec["inputs"]
    headers = [
        a["label"] + ("（" + a["unit"] + "）" if a["type"] == "Nat" else "")
        for a in inputs
    ]

    def show(val):
        return ("はい" if val else "いいえ") if type(val) is bool else str(val)

    rows = [
        [*map(show, args), spec["outcomes"][code]] for args, code in record["examples"]
    ]
    return format_table([*headers, "結果"], rows)


def read_diagram(head, spec):
    """Recover decisions from emitted nodes and labelled edges without calling the renderer."""
    blocks = re.findall(r"```mermaid\nflowchart TD\n(.*?)\n```", head, re.DOTALL)
    require(len(blocks) == 1, "判定図が見つかりません")
    questions, edges, results = {}, {}, {}
    codes = {v: k for k, v in spec["outcomes"].items()}
    for line in blocks[0].splitlines():
        if m := re.fullmatch(r'  Q([0-9]+)\("([0-9]+)　([^"]+)か"\)', line):
            require(m[1] == m[2] and int(m[1]) not in questions, "判定番号が異なります")
            questions[int(m[1])] = read_condition(m[3], spec)
        elif m := re.fullmatch(r"  Q([0-9]+) -->\|(はい|いいえ)\| ([AQ][0-9]+)", line):
            edge = (int(m[1]), m[2])
            require(edge not in edges, "重複する分岐です")
            edges[edge] = m[3]
        elif m := re.fullmatch(r'  (A[0-9]+)\["([^"]+)"\]:::(yes|no|result)', line):
            require(m[1] not in results and m[2] in codes, "不明な結果です")
            results[m[1]] = codes[m[2]]
        else:
            require(line.startswith("  classDef "), "未対応の作図命令です")
    require(
        len(edges) == 2 * len(questions)
        and set(results) == {v for v in edges.values() if v.startswith("A")},
        "図に過不足があります",
    )

    def target(step, answer):
        ref = edges.get((step, answer))
        require(ref is not None, "図の分岐が足りません")
        return int(ref[1:]) if ref[0] == "Q" else results[ref]

    require(
        sorted(questions) == list(range(1, len(questions) + 1)),
        "判定番号が連続していません",
    )
    return [
        (questions[n], target(n, "はい"), target(n, "いいえ"))
        for n in sorted(questions)
    ]


def check_text(doc, lex, trace):
    """Parse what was actually printed, including the final Markdown paragraph boundaries."""
    parts = doc.split('<a id="rule-')
    require(len(parts) == 1 + len(lex["rules"]), "章の数が合いません")
    require(mermaid(overview(lex)) in parts[0], "全体図に差異があります")
    for spec, part in zip(lex["rules"], parts[1:], strict=True):
        record = trace["records"][spec["name"]]
        require(part.startswith(spec["id"] + '"></a>'), "章の識別子が異なります")
        head, sep, tail = part.partition("### 判定の規則\n\n")
        body, end, after = tail.partition("\n\n### 境界での動作例\n\n")
        require(sep and end, "判定文が見つかりません")
        rows = parse(body.split("\n\n"), spec)
        require(rows == record["decisions"], "文書と Lean の判定が異なります")
        require(read_diagram(head, spec) == rows, "図と判定文が異なります")
        require(
            after.startswith(cases(spec, record) + "\n\n"),
            "入力例と実行結果が異なります",
        )


def render(lex, trace):
    records = trace["records"]
    loop = "constants" in trace
    total = sum(r.get("comparisons", 0) for r in records.values())
    used = sum(r["included"] for r in records.values())
    props = sum("reading" in r for r in records.values())
    trace["summary"] = {
        "rules": len(lex["rules"]),
        "examples": sum(len(s["examples"]) for s in lex["rules"]),
        "comparisons": total,
        "translated_theorems": props,
        "included": used,
        "declarations": len(records),
    }
    lines = [
        "# " + lex["title"],
        "## 全体図",
        "全体図は判定を目的別にまとめたものです。各章の図では、判定1から「はい」「いいえ」の矢印をたどると結果が分かります。",
        mermaid(overview(lex)),
        "\n".join(
            f"- [{s['id']}　{s['question']}](#rule-{s['id']})" for s in lex["rules"]
        ),
    ]
    for spec in lex["rules"]:
        rid = spec["id"]
        name = spec["name"]
        r = records[name]
        terms = [
            f"「{a['label']}」は、{a['meaning']}を指します。"
            for a in spec["inputs"]
            if "meaning" in a
        ]
        lines += [
            f'<a id="rule-{rid}"></a>',
            f"## {rid}　{spec['question']}",
            *terms,
            mermaid(diagram(r["decisions"], spec)),
            "### 判定の規則",
            *r["sentences"],
            "### 境界での動作例",
            cases(spec, r),
        ]
        inputs = []
        for a in spec["inputs"]:
            meaning = (
                a["predicate"] + "ときに `true`"
                if a["type"] == "Bool"
                else "0以上の整数（" + a["unit"] + "）"
            )
            if a["type"] == "Bool" and not a["predicate"].endswith(
                ("した", "ない", "いる")
            ):
                meaning = a["predicate"] + "なら `true`"
            inputs.append(f"- {a['label']}（`{a['name']}`）は{meaning}。")
        results = "\n".join(
            f"- 戻り値 `{k}` は「{v}」を表します。"
            for k, v in sorted(spec["outcomes"].items())
        )
        lines += [
            "### 入力と結果の対応",
            "\n".join(inputs),
            results,
        ]
        if text := readings(trace, name):
            lines += ["### Lean で証明された性質", text]
        lines += [
            (
                f"[Lean の定義 `{name}`]({location(r, trace)})　"
                f"[判定文との一致 `{r['equivalence']}`](Equivalence.lean)　[全体図に戻る](#全体図)"
            )
        ]
    lines += ['<a id="scope"></a>', "## 定数と対象範囲" if loop else "## 検証範囲"]
    if loop:
        rows = []
        for n, label in trace["constants"].items():
            r = records[n]
            rows.append([label, r["body"][1], f"[`{n}`]({location(r, trace)})"])
        lines += [
            format_table(["定数", "値", "定義"], rows),
            "上限を引数で受け取る判定では、呼び出し側が実際の上限を指定します。",
            readings(trace, "constants"),
            "\n".join(
                f"- [{label}]({location(records[n], trace)})は、{desc}"
                for n, label, desc in trace["measures"]
            ),
            (
                f"`{trace['namespace']}` 直下の宣言{len(records)}件のうち、{used}件を掲載しました。"
                f"このうち{props}件は原文の定理を日本語で説明しています。"
            ),
            "次の実行モデルは対象外です。ループ全体や他の実装との一致は判定ごとの証明からは分かりません。",
            "、".join("`" + n + "`" for n, r in records.items() if not r["included"]),
            "表の結果は Lean で計算した値です。",
        ]
    else:
        lines += ["動作例は用語辞書に記録した期待値と Lean の実行結果を照合しました。"]
    lines += [
        (
            f"判定文を読み戻して作った式と元の Lean 関数は、すべての入力で結果が一致することを Lean で証明しました。"
            f"さらに、具体的な入力{total:,}件で文書の判定と Lean の実行結果を比較しました。"
        ),
        "用語の意味や入力値の決め方が現場の意図に合うかは、人が確認してください。実際の処理が判定どおりに動くかは別途検証が必要です。",
        f"対象は `{trace['namespace']}` 直下の宣言です。生成元の識別値は `{trace['source_sha256']}` です。",
    ]
    doc = "\n\n".join(lines) + "\n"
    check_text(doc, lex, trace)
    trace["markdown_sha256"] = digest(doc.encode())
    return doc
