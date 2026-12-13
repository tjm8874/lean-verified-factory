"""A reversible Japanese decision language. No text from the interview is evaluated."""

import json
import operator
import re

OPS = {
    "lt": operator.lt,
    "le": operator.le,
    "ge": operator.ge,
    "gt": operator.gt,
    "eq": operator.eq,
}
SUFFIX = {"lt": "未満", "le": "以下", "ge": "以上", "gt": "を超える", "eq": "と等しい"}
# Keep the parse direction explicit so a typo in the renderer cannot silently redefine a comparison.
PARSE = {"未満": "lt", "以下": "le", "以上": "ge", "を超える": "gt", "と等しい": "eq"}
MAX_STEPS = 16


def require(ok, message):
    if not ok:
        raise ValueError(message)


def key(x):
    return json.dumps(x, ensure_ascii=False, allow_nan=False)


def var(name):
    return ("var", name)


def phrase(atom, spec):
    inputs = {a["name"]: a for a in spec["inputs"]}
    if atom[0] == "var":
        return inputs[atom[1]]["predicate"]
    op, (_, name), rhs = atom
    left = inputs[name]
    word = inputs[rhs[1]]["label"] if rhs[0] == "var" else str(rhs[1]) + left["unit"]
    return left["label"] + "が" + word + SUFFIX[op]


def read_condition(text, spec):
    matches = []
    for a in spec["inputs"]:
        name = a["name"]
        if a["type"] == "Bool":
            if a["predicate"] == text:
                matches.append(var(name))
            continue
        prefix = a["label"] + "が"
        if not text.startswith(prefix):
            continue
        for suffix, op in PARSE.items():
            if not text.endswith(suffix):
                continue
            rhs = text[len(prefix) : -len(suffix)]
            for b in spec["inputs"]:
                if (
                    b["type"] == "Nat"
                    and b["name"] != name
                    and a["unit"] == b["unit"]
                    and b["label"] == rhs
                ):
                    matches.append((op, var(name), var(b["name"])))
            m = re.fullmatch(r"(0|[1-9][0-9]{0,14})" + re.escape(a["unit"]), rhs)
            if m:
                matches.append((op, var(name), ("nat", int(m[1]))))
    require(len(matches) == 1, "未登録、単位違い、または複数の意味を持つ条件 " + text)
    return matches[0]


def action(target, spec):
    return (
        f"判定{target}に進む" if isinstance(target, int) else spec["outcomes"][target]
    )


def connective(predicate):
    return "場合は" if predicate.endswith(("した", "ない", "いる")) else "なら"


def sentences(rows, spec):
    lines = []
    for i, (atom, yes, no) in enumerate(rows, 1):
        cond = phrase(atom, spec)
        lines.append(
            f"判定{i}　{cond}{connective(cond)}、{action(yes, spec)}。そうでなければ、{action(no, spec)}。"
        )
    return lines


def parse(lines, spec):
    require(type(lines) is list and 1 <= len(lines) <= MAX_STEPS, "判定文は1〜16件です")
    results = {label: code for code, label in spec["outcomes"].items()}
    rows = []
    for i, sentence in enumerate(lines, 1):
        require(
            isinstance(sentence, str) and len(sentence) <= 512,
            "判定文を確認してください",
        )
        m = re.fullmatch(
            r"判定([1-9][0-9]?)　([^。、]+?)(?:なら|場合は)、([^。、]+)。そうでなければ、([^。、]+)。",
            sentence,
        )
        require(m and int(m[1]) == i, f"判定{i}の番号か文法が違います")

        def read(word, step=i):
            if word in results:
                return results[word]
            index = re.fullmatch(r"判定([1-9][0-9]?)に進む", word)
            require(
                index and step < int(index[1]) <= len(lines),
                "未定義の結果または循環する行先 " + word,
            )
            return int(index[1])

        rows.append((read_condition(m[2], spec), read(m[3]), read(m[4])))
    # A forward tree numbered in yes-first preorder has exactly one canonical spelling.
    order = []

    def visit(i, ancestors):
        if not isinstance(i, int):
            return
        require(i not in order, "同じ判定に複数の経路が合流しています")
        order.append(i)
        atom, yes, no = rows[i - 1]
        require(
            yes != no and atom not in ancestors, f"判定{i}の条件か行先が重複しています"
        )
        visit(yes, ancestors | {atom})
        visit(no, ancestors | {atom})

    visit(1, set())
    require(
        order == list(range(1, len(rows) + 1)),
        "到達不能の判定があります。成立側から順に番号を付けてください",
    )
    require(
        sentences(rows, spec) == lines,
        "表記を正規化してください " + " ".join(sentences(rows, spec)),
    )
    return rows


def value(t, env):
    return env[t[1]] if t[0] == "var" else t[1]


def run(rows, env, coverage=None):
    node = 1
    while isinstance(node, int):
        atom, yes, no = rows[node - 1]
        if atom[0] == "var":
            flag = env[atom[1]]
        else:
            a, b = value(atom[1], env), value(atom[2], env)
            flag = OPS[atom[0]](a, b)
            if a == b and coverage is not None:
                coverage.add((node, "equal"))
        if coverage is not None:
            coverage.add((node, flag))
        node = yes if flag else no
    return node


class TestNeeded(Exception):
    pass


def reduce_term(e, known):
    """Split on an unknown atom without presuming an evaluation order in native code."""

    def ev(x):
        return reduce_term(x, known)

    op, *xs = e
    if op == "if":
        return ev(xs[1]) if ev(xs[0]) else ev(xs[2])
    if op in ("nat", "bool"):
        return xs[0]
    if op == "and":
        return ev(xs[0]) and ev(xs[1])
    if op == "or":
        return ev(xs[0]) or ev(xs[1])
    if op == "not":
        return not ev(xs[0])
    if op == "eq" and xs[1] in (("bool", True), ("bool", False)):
        return ev(xs[0]) == xs[1][1]
    require(op in OPS or op == "var", "変換対象外の判定 " + str(e))
    if e not in known:
        raise TestNeeded(e)
    return known[e]


def from_expr(expr, spec):
    """Lower a typed Lean expression to canonical numbered decisions."""
    count = 0

    def branch(known):
        nonlocal count
        try:
            result = key(reduce_term(expr, known))
            require(result in spec["outcomes"], "辞書にない戻り値 " + result)
            return result
        except TestNeeded as decision:
            atom = decision.args[0]
        count += 1
        require(count <= 256, "分岐が多すぎます。判定を分割してください")
        require(
            atom[0] == "var" or (atom[1][0] == "var" and atom[2][0] in {"var", "nat"}),
            "比較は入力と変数または数値に限定します",
        )
        require(
            read_condition(phrase(atom, spec), spec) == atom, "判定と辞書が一致しません"
        )
        yes, no = branch({**known, atom: True}), branch({**known, atom: False})
        return yes if yes == no else (atom, yes, no)

    rows = []

    def walk(tree):
        if isinstance(tree, str):
            return tree
        n = len(rows) + 1
        rows.append(None)
        atom, yes, no = tree
        rows[n - 1] = (atom, walk(yes), walk(no))
        return n

    require(walk(branch({})) == 1, "定数になった判定です。条件を見直してください")
    return rows
