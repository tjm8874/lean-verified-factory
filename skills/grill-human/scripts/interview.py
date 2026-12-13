"""Validate interview data before any code is emitted. Keep private answers out of the bundle."""

import hashlib
import json
import re
from collections import Counter
from copy import deepcopy

from cnl import key, parse, require, run

FORMAT = 1
TOKEN = re.compile(r"[a-z][A-Za-z0-9_]{0,47}")
RESERVED = {
    "abbrev",
    "axiom",
    "by",
    "class",
    "def",
    "deriving",
    "do",
    "else",
    "end",
    "example",
    "false",
    "for",
    "forall",
    "fun",
    "if",
    "import",
    "in",
    "instance",
    "let",
    "match",
    "mutual",
    "namespace",
    "noncomputable",
    "open",
    "partial",
    "private",
    "protected",
    "return",
    "section",
    "structure",
    "syntax",
    "theorem",
    "then",
    "true",
    "unsafe",
    "where",
    "with",
}
LABEL = re.compile(r"[ぁ-んァ-ヶー一-龥々〇Ａ-Ｚａ-ｚ０-９A-Za-z0-9]+")
PENDING = {"未定", "未確認", "保留", "不明", "tbd", "todo", "?", "？"}


def encode(x):
    return (
        json.dumps(x, ensure_ascii=False, indent=2, sort_keys=True, allow_nan=False)
        + "\n"
    ).encode()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def unique(pairs):
    out = {}
    for k, v in pairs:
        require(k not in out, "重複した JSON キー " + k)
        out[k] = v
    return out


def read_json(path):
    require(path.stat().st_size <= 1_000_000, "入力は1 MB以内に分割してください")
    return json.loads(path.read_text(encoding="utf8"), object_pairs_hook=unique)


def fields(d, keys):
    require(type(d) is dict and set(d) == set(keys.split()), "必要な項目 " + keys)


def label(s):
    require(
        isinstance(s, str)
        and 1 <= len(s) <= 48
        and LABEL.fullmatch(s)
        and s.lower() not in PENDING,
        f"語彙には確定した日本語、英字、数字を使ってください {s!r}",
    )
    return s


def token(s):
    require(
        isinstance(s, str) and TOKEN.fullmatch(s) and s not in RESERVED,
        f"識別子を確認してください {s!r}",
    )


def complete(s):
    return (
        isinstance(s, str)
        and 0 < len(s.strip()) <= 4000
        and s.strip().lower() not in PENDING
        and not any(ord(c) < 32 and c not in "\n\t" for c in s)
    )


def unanswered(plan):
    fields(plan, "format title request questions rules baseline")
    require(complete(plan["request"]), "元の発言を記録してください")
    require(type(plan["questions"]) is list, "questions は配列です")
    questions = []
    for q in plan["questions"]:
        fields(q, "ask answer")
        require(complete(q["ask"]), "質問を入力してください")
        if not complete(q["answer"]):
            questions.append(q["ask"])
    return questions


def unique_values(items, description):
    require(all(n == 1 for n in Counter(items).values()), "重複した" + description)


def check_spec(spec):
    fields(spec, "id name topic question inputs outcomes examples")
    rid = spec["id"]
    require(
        isinstance(rid, str) and re.fullmatch(r"R[0-9]{2,5}", rid),
        "要求IDは R と2〜5桁の数字です",
    )
    token(spec["name"])
    label(spec["topic"])
    label(spec["question"])
    inputs = spec["inputs"]
    require(type(inputs) is list and 1 <= len(inputs) <= 12, "入力は1〜12個です")
    for a in inputs:
        require(
            isinstance(a, dict) and a.get("type") in ("Nat", "Bool"),
            "対応型は Nat と Bool です",
        )
        keys = "name label type " + ("unit" if a["type"] == "Nat" else "predicate")
        if "meaning" in a:
            label(a["meaning"])
            keys += " meaning"
        fields(a, keys)
        token(a["name"])
        label(a["label"])
        if a["type"] == "Nat":
            require(not a["label"][0].isdigit(), "数量名を数字で始めることはできません")
            label(a["unit"])
            require(
                not any(ch.isdigit() for ch in a["unit"]),
                "単位に数字を含めることはできません",
            )
        else:
            label(a["predicate"])
    for k in ("name", "label", "predicate"):
        unique_values([a[k] for a in inputs if k in a], k)
    outcomes = spec["outcomes"]
    require(
        type(outcomes) is dict
        and (
            set(outcomes) == {"true", "false"}
            or 2 <= len(outcomes) <= 16
            and all(re.fullmatch("0|[1-9][0-9]{0,8}", k) for k in outcomes)
        ),
        "結果は true と false、または2〜16種類の自然数コードで指定してください",
    )
    for result in outcomes.values():
        require(
            not re.fullmatch(r"判定[0-9]+に進む", label(result)),
            "判定番号を結果に使えません",
        )
    unique_values(outcomes.values(), "結果")
    cases = spec["examples"]
    require(
        type(cases) is list and 2 <= len(cases) <= 128,
        "異なる結果の具体例を2件以上、128件以内で用意してください",
    )
    for ex in cases:
        fields(ex, "args expect")
        require(
            type(ex["args"]) is list and len(ex["args"]) == len(inputs),
            "入力例の引数の数が違います",
        )
        for a, x in zip(inputs, ex["args"], strict=True):
            ok = (
                type(x) is bool
                if a["type"] == "Bool"
                else type(x) is int and 0 <= x < 10**15
            )
            require(ok, "入力例の型または範囲を確認してください " + a["name"])
        require(key(ex["expect"]) in outcomes, "結果の型または値を確認してください")
    unique_values([tuple(e["args"]) for e in cases], "入力例")
    require(
        {key(ex["expect"]) for ex in cases} == set(outcomes),
        "各結果に対する入力例が必要です",
    )


def glossary(data):
    fields(data, "format title rules")
    require(
        type(data["format"]) is int and data["format"] == FORMAT, "未対応の形式です"
    )
    label(data["title"])
    rules = data["rules"]
    require(
        type(rules) is list and 1 <= len(rules) <= 24,
        "判定規則を1〜24件指定してください",
    )
    for spec in rules:
        check_spec(spec)
    for field in ("id", "name"):
        unique_values([s[field] for s in rules], field)
    return data


def check_examples(rows, spec):
    coverage = set()
    names = [a["name"] for a in spec["inputs"]]
    seen = set()
    for ex in spec["examples"]:
        got = run(rows, dict(zip(names, ex["args"], strict=True)), coverage)
        require(
            got == key(ex["expect"]),
            f"{spec['id']} 入力 {ex['args']} の判定は {got}、期待値は {key(ex['expect'])} です",
        )
    for n, (atom, _, _) in enumerate(rows, 1):
        seen.update(
            [atom[1]] if atom[0] == "var" else [x[1] for x in atom[1:] if x[0] == "var"]
        )
        for value, branch in ((True, "成立"), (False, "不成立")):
            require(
                (n, value) in coverage,
                f"{spec['id']} 判定{n}の{branch}側を通る例がありません",
            )
        if atom[0] != "var":
            require(
                (n, "equal") in coverage,
                f"{spec['id']} 判定{n}の境界値が等しい場合を確認してください",
            )
    require(
        seen == set(names), f"{spec['id']} 未使用の入力 {sorted(set(names) - seen)}"
    )


def review(plan):
    pending = unanswered(plan)
    require(not pending, "未回答の確認事項\n" + "\n".join(pending))
    require(
        plan["baseline"] is None
        or isinstance(plan["baseline"], str)
        and re.fullmatch("[0-9a-f]{64}", plan["baseline"]),
        "変更元の識別値が不正です",
    )
    require(type(plan["rules"]) is list, "rules は配列です")
    specs = []
    for rule in plan["rules"]:
        require(isinstance(rule, dict) and "sentences" in rule, "判定文がありません")
        specs.append({k: v for k, v in rule.items() if k != "sentences"})
    lex = glossary({"format": plan["format"], "title": plan["title"], "rules": specs})
    graphs = {}
    for spec, rule in zip(specs, plan["rules"], strict=True):
        rows = parse(rule["sentences"], spec)
        check_examples(rows, spec)
        graphs[spec["name"]] = rows
    # A later edit of the draft must not silently change a previously reviewed glossary.
    return deepcopy(lex), graphs, digest(encode([plan, graphs]))


def example_inputs(inputs, values):
    def describe(a, x):
        if a["type"] == "Bool":
            return a["label"] + "=" + ("はい" if x else "いいえ")
        return a["label"] + "=" + str(x) + a["unit"]

    return "、".join(describe(a, x) for a, x in zip(inputs, values, strict=True))


def summary(plan, previous=None):
    lex, graphs, fingerprint = review(plan)
    lines = [lex["title"], "元の発言　" + plan["request"]]
    for q in plan["questions"]:
        lines.append(q["ask"] + "　" + q["answer"])
    for rule in plan["rules"]:
        lines += [
            "",
            rule["id"] + "　" + rule["topic"] + "　" + rule["question"],
            *rule["sentences"],
        ]
        for a in rule["inputs"]:
            lines.append(
                a["label"] + "　" + a["type"] + "　" + (a.get("unit") or a["predicate"])
            )
            if "meaning" in a:
                lines.append(
                    "　" + a["label"] + "は「" + a["meaning"] + "」を指します。"
                )
        for case in rule["examples"]:
            vals = example_inputs(rule["inputs"], case["args"])
            lines.append(vals + " → " + rule["outcomes"][key(case["expect"])])
    if previous:
        lines += ["", "前の版との差分", *changes(previous, lex, graphs)]
    lines += ["", "REVIEW_SHA256=" + fingerprint]
    return "\n".join(lines)


def changes(previous, lex, graphs):
    before, old_graphs = previous
    old = {s["id"]: s for s in before["rules"]}
    new = {s["id"]: s for s in lex["rules"]}
    result = []
    for rid in sorted(old.keys() | new.keys()):
        if rid not in old or rid not in new:
            result.append(rid + ("　追加" if rid in new else "　削除"))
            continue
        x, y = old[rid], new[rid]
        a, b = old_graphs[x["name"]], graphs[y["name"]]
        if x == y and a == b:
            continue
        if x["inputs"] != y["inputs"]:
            result.append(
                rid
                + "　入力の意味または型が変わりました。新旧の例を個別に確認してください"
            )
            continue
        witnesses = []
        for vals in dict.fromkeys(
            tuple(ex["args"]) for ex in x["examples"] + y["examples"]
        ):
            inputs = dict(zip((v["name"] for v in x["inputs"]), vals, strict=True))
            left, right = run(a, inputs), run(b, inputs)
            if (left, x["outcomes"][left]) != (right, y["outcomes"][right]):
                witnesses.append(
                    f"{rid}　{example_inputs(y['inputs'], vals)}　{x['outcomes'][left]}（{left}）→ {y['outcomes'][right]}（{right}）"
                )
        result.extend(
            witnesses or [rid + "　変更あり。登録した例では結果の違いを確認できません"]
        )
    return result or ["判定と用語に変更はありません"]
