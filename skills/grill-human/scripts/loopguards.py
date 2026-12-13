"""Controlled readings of a small collection of theorem shapes. Refuse to guess."""

import json
from pathlib import Path

from cnl import OPS, SUFFIX, action, connective, require
from interview import digest
from kernel import unpack

WORDS = json.loads(
    (Path(__file__).resolve().parent.parent / "assets/loopguards.json").read_text(
        encoding="utf8"
    )
)
RULES = {r["name"]: r for r in WORDS["rules"]}
PIN = "8aeb0214366919c35316c56360e1371b1e602084"
SOURCE = "4fcdc974ead29710b6ebcf2e57bcdea34098a347bbba795b06d7dc627f59f661"


def definitions(records):
    rows = []
    for n, label in WORDS["measures"].items():
        d = records[n]
        left, right = d["args"]
        require(
            d["body"] == ("sub", ("var", right), ("var", left)),
            "change to measure " + n,
        )
        rows.append(
            (
                n,
                label,
                f"{WORDS['terms'][right]}から{WORDS['terms'][left]}を引く。結果が負になる場合は0とする。",
            )
        )
    return rows


def flag(name, positive):
    return WORDS["flags"][name][0 if positive else 1]


def condition(e):
    op, *xs = e
    if op in OPS and all(x[0] == "var" for x in xs):
        return WORDS["terms"][xs[0][1]] + "が" + WORDS["terms"][xs[1][1]] + SUFFIX[op]
    if op == "eq" and xs[0][0] == "var" and xs[1][0] == "bool":
        return flag(xs[0][1], xs[1][1])
    if op in ("and", "or"):
        word = "かつ" if op == "and" else "または"
        return "（" + condition(xs[0]) + "）" + word + "（" + condition(xs[1]) + "）"
    raise ValueError("unsupported premise: " + repr(e))


def bind(call, theorem):
    """Match a direct call, accounting for fixed boolean arguments and alpha-renaming."""
    require(call[0] == "call" and call[1] in RULES, "unknown subject")
    spec = RULES[call[1]]
    fixed = []
    for arg, value in zip(spec["args"], call[2:], strict=True):
        if value[0] == "bool":
            fixed.append(flag(arg, value[1]))
        else:
            require(
                value[0] == "var" and WORDS["terms"][arg] == WORDS["terms"][value[1]],
                "changed call signature",
            )
            require(value[1] in theorem["args"], "unbound variable")
    return spec, fixed


def statement(t, records):
    e, hs = t["body"], t["assumptions"]
    if not hs and e[0] == "and":
        labels = []
        for lt in e[1:]:
            require(
                lt[:2] == ("lt", ("nat", 0)) and lt[2][0] == "call" and len(lt[2]) == 2,
                "unknown constant theorem",
            )
            labels.append(WORDS["constants"][lt[2][1]])
        return "constants", "と".join(labels) + "は、どちらも0より大きい。"
    if e[0] == "eq" and e[1][0] == "call" and e[2][0] in ("nat", "bool"):
        spec, fixed = bind(e[1], t)
        conds = [condition(h) for h in hs] + fixed
        require(len(conds) == 1, "unknown number of premises")
        result = action(str(e[2][1]).lower(), spec)
        if hs and hs[0][0] == "or" and hs[0][2][0] == "and":
            first, both = hs[0][1:]
            first, left, right = (
                condition(first),
                condition(both[1]),
                condition(both[2]),
            )
            if (
                first.endswith("以上")
                and left.endswith("以上")
                and right.endswith("た")
            ):
                return spec[
                    "name"
                ], f"{first}なら、{result}。{left}で、{right}場合も、{result}。"
        return spec["name"], conds[0] + connective(conds[0]) + "、" + result + "。"
    if e[0] == "lt" and len(hs) == 1:
        before = e[2]
        require(
            before[0] == "call" and before[1] in WORDS["measures"], "unknown measure"
        )
        require(
            hs[0][0] == "eq" and hs[0][2] == ("bool", True), "unknown guard premise"
        )
        call = hs[0][1]
        spec, fixed = bind(call, t)
        require(not fixed and before[2:] == call[2:4], "unexpected domain")
        require(
            [x[1] for x in before[2:]] == list(records[before[1]]["args"]),
            "measure inputs changed",
        )
        require(
            e[1] == ("call", before[1], ("add", before[2], ("nat", 1)), before[3]),
            "unsupported step",
        )
        subject = WORDS["terms"][before[2][1]]
        desc = WORDS["measures"][before[1]]
        return spec[
            "name"
        ], f"{action('true', spec)}とき、{subject}を1増やすと、{desc}は減る。"
    raise ValueError("untranslated theorem " + t["name"])


def proof_index(records):
    by_subject = {k: [] for k in ["constants", *RULES]}
    for n, t in records.items():
        if t["kind"] == "theorem":
            subject, reading = statement(t, records)
            by_subject[subject].append((n, reading))
    return by_subject


def describe(records, source):
    mapped = set(RULES) | set(WORDS["constants"]) | set(WORDS["measures"])
    require(mapped <= records.keys(), "a documented declaration is missing")
    for n, r in records.items():
        if n in WORDS["excluded"]:
            require(r["kind"] == "def", "new kind of excluded declaration " + n)
            r["included"] = False
        else:
            require((n in mapped) == (r["kind"] == "def"), "unmapped declaration " + n)
            r.update(unpack(r))
            r["included"] = True
        del r["expr"]
    for n in WORDS["constants"]:
        require(
            records[n]["body"][0] == "nat" and not records[n]["args"],
            "not a constant " + n,
        )
    proofs = proof_index(records)
    for subject, items in proofs.items():
        for decl, reading in items:
            records[decl].update(reading=reading, subject=subject)
    rules = []
    for n, d in RULES.items():
        args = []
        for name in d["args"]:
            t = records[n]["args"][name]
            a = {"name": name, "label": WORDS["terms"][name], "type": t}
            if t == "Nat":
                a["unit"] = (
                    "行"
                    if n.startswith("canContinue")
                    else "回"
                    if n == "canRetryStep"
                    else "ステップ"
                )
            else:
                a["predicate"] = flag(name, True)
            args.append(a)
        examples = [
            {
                "args": [
                    records[x[1:]]["body"][1]
                    if isinstance(x, str) and x.startswith("$")
                    else x
                    for x in row
                ]
            }
            for row in d["examples"]
        ]
        rules.append(
            {
                "id": "R" + d["id"],
                "topic": "行を読む" if d["id"] in ("01", "02") else "処理を進める",
                "name": n,
                "question": d["question"],
                "short": d["topic"],
                "outcomes": d["outcomes"],
                "inputs": args,
                "examples": examples,
            }
        )
    lex = {"format": 1, "title": WORDS["title"], "rules": rules}
    extra = {
        "revision": PIN if digest(source) == SOURCE else None,
        "constants": WORDS["constants"],
        "measures": definitions(records),
    }
    return lex, extra
