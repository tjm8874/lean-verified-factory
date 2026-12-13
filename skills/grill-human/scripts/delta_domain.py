"""Search for witnesses on a shared Bool / Nat domain, without inferring equality."""

import itertools
import math
import re

import cnl
from cnl import require
from interview import fields
from roundtrip import SCOPE


def index(bundle):
    lex, trace = bundle
    require(trace["namespace"] == SCOPE, "FactoryRules のみ比較できます")
    return {
        r["id"]: (r, trace["records"][r["name"]]["decisions"]) for r in lex["rules"]
    }


def reference(data, bundle):
    fields(data, "schema commit source_sha256 glossary_sha256 checkpoint_sha256 rules")
    rules = index(bundle)
    require(
        data["schema"] == "factory.reference.v1"
        and re.fullmatch(r"[a-f0-9]{40}(?:[a-f0-9]{24})?", data["commit"])
        and re.fullmatch(r"[a-f0-9]{64}", data["checkpoint_sha256"])
        and data["source_sha256"] == bundle[1]["source_sha256"]
        and data["glossary_sha256"] == bundle[1]["glossary_sha256"]
        and type(data["rules"]) is dict
        and set(data["rules"]) == set(rules),
        "基準と台帳の記録が一致しません",
    )
    for units in data["rules"].values():
        require(
            type(units) is dict
            and all(re.fullmatch("U[0-9]{2,8}", uid) for uid in units)
            and "predicate" in units.values()
            and set(units.values()) <= {"predicate", "caller"},
            "要求の対応を確認してください",
        )
    return data


def axis(item):
    if type(item) is list:
        require(
            len(item) == 2
            and all(type(n) is int for n in item)
            and 0 <= item[0] <= item[1] < 10**15,
            "範囲は両端を含む自然数の組です",
        )
        return range(item[0], item[1] + 1)
    fields(item, "one_of")
    ns = item["one_of"]
    require(
        type(ns) is list
        and 1 <= len(ns) <= 64
        and all(type(n) is int and 0 <= n < 10**15 for n in ns)
        and len(set(ns)) == len(ns),
        "列挙値は重複のない自然数を1〜64件指定してください",
    )
    return tuple(sorted(ns))


def validate(bounds, rules):
    require(
        type(bounds) is dict and set(bounds) == set(rules),
        "すべての要求に範囲を指定してください",
    )
    for rid, (spec, _) in rules.items():
        names = {a["name"] for a in spec["inputs"] if a["type"] == "Nat"}
        row = bounds[rid]
        require(
            type(row) is dict and set(row) == names,
            rid + " の自然数の範囲を確認してください",
        )
        for value in row.values():
            axis(value)


def points(axes, examples, numbers, budget):
    """Keep range() lazy. Never feed a huge axis into itertools.product."""
    count = None if None in axes else math.prod(map(len, axes))
    if count is not None and count <= budget:
        yield from itertools.product(*axes)
        return
    seeds = {0, 1} | {n + i for n in numbers for i in (-1, 0, 1) if n + i >= 0}
    small = []
    for values in axes:
        if values is None:
            small.append(sorted(seeds))
        elif len(values) <= 64:
            small.append(values)
        else:
            small.append(
                sorted({values[0], values[-1]} | {n for n in seeds if n in values})
            )
    for ex in examples:
        args = ex["args"]
        if all(pool is None or x in pool for x, pool in zip(args, axes, strict=True)):
            yield tuple(args)
    yield from itertools.product(*small)


def search(left, right, allow, bounds, budget):
    a, rows_a = left
    b, rows_b = right
    rid = a["id"]
    if any(a[k] != b[k] for k in a if k != "examples"):
        return {"id": rid, "classification": "incompatible", "reason": "contract"}
    if allow not in a["outcomes"]:
        return {"id": rid, "classification": "incompatible", "reason": "allow_result"}
    names = [x["name"] for x in a["inputs"]]
    axes = [
        (False, True)
        if x["type"] == "Bool"
        else (axis(bounds[x["name"]]) if bounds is not None else None)
        for x in a["inputs"]
    ]
    size = None if None in axes else math.prod(map(len, axes))
    literals = {
        atom[2][1]
        for atom, _, _ in [*rows_a, *rows_b]
        if atom[0] != "var" and atom[2][0] == "nat"
    }
    seen = set()
    examples = a["examples"] + b["examples"]
    found = {}
    for args in points(axes, examples, literals, budget):
        if args in seen:
            continue
        seen.add(args)
        env = dict(zip(names, args, strict=True))
        before, after = cnl.run(rows_a, env), cnl.run(rows_b, env)
        if (before == allow) != (after == allow):
            change = "added" if after == allow else "removed"
            found.setdefault(
                change, {"inputs": env, "reference": before, "candidate": after}
            )
        if len(seen) == budget:
            break
    require(seen, "比較できる入力がありません")
    return {
        "id": rid,
        "bounds": bounds,
        "domain_size": size,
        "tested": len(seen),
        "exhaustive_search": len(seen) == size,
        "outside_bounds": "not_checked" if bounds else "none",
        "observations": found,
    }
