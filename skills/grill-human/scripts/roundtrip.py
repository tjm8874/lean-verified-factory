"""Compile reviewed decisions and independently read them back through Lean's environment."""

import itertools
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import cnl
from cnl import require
from interview import check_examples, digest, encode, glossary
from kernel import AXIOMS, TOOLCHAIN, extract, lean, unpack

SCOPE = "FactoryRules"
SYMBOLS = {"lt": "<", "le": "≤", "ge": "≥", "gt": ">", "eq": "="}


def arguments(spec):
    return " ".join(a["name"] for a in spec["inputs"])


def binders(spec):
    return " ".join(f"({a['name']} : {a['type']})" for a in spec["inputs"])


def guard(atom):
    if atom[0] == "var":
        return atom[1]
    op, lhs, rhs = atom
    return f"{lhs[1]} {SYMBOLS[op]} {rhs[1]}"


def expression(rows, node=1, indent="  "):
    if not isinstance(node, int):
        return node
    atom, yes, no = rows[node - 1]

    def branch(child):
        prefix = "\n" + indent + "  " if isinstance(child, int) else " "
        return prefix + expression(rows, child, indent + "  ")

    return f"if {guard(atom)} then{branch(yes)}\n{indent}else{branch(no)}"


def compile_lean(lex, graphs):
    """Only identifiers, types, booleans and numeric tokens enter the Lean file."""
    pieces = ["namespace " + SCOPE]
    for spec in lex["rules"]:
        n = spec["name"]
        output = "Bool" if "true" in spec["outcomes"] else "Nat"
        pieces.append(
            f"-- {spec['id']}\ndef {n} {binders(spec)} : {output} :=\n  "
            + expression(graphs[n])
        )
    pieces.append("end " + SCOPE)
    return ("\n\n".join(pieces) + "\n").encode()


def proof_file(scope, lex, records):
    """Generate propositions using only the decisions parsed back from the actual sentences."""
    chunks = ["import Design\nimport Lean\n\nnamespace FactoryChecks"]
    for spec in lex["rules"]:
        r = records[spec["name"]]
        rows = cnl.parse(r["sentences"], spec)
        fn = scope + "." + spec["name"]
        name = "equiv_" + spec["id"]
        r["equivalence"] = name
        statement = (
            f"theorem {name} {binders(spec)} :\n"
            f"    {fn} {arguments(spec)} =\n      ({expression(rows, indent='       ')}) := by\n"
        )
        # On a freshly generated definition rfl suffices. For equivalent boolean syntax,
        # separate the finitely many guard truth values. Never admit a missing proof.
        bools = [a["name"] for a in spec["inputs"] if a["type"] == "Bool"]
        tests = list(
            dict.fromkeys(guard(atom) for atom, _, _ in rows if atom[0] != "var")
        )
        if len(bools) + len(tests) > 10:
            proof = "  rfl"
        else:
            cases = [f"cases {b}" for b in bools] + [
                f"by_cases ruleCase{i} : {t}" for i, t in enumerate(tests)
            ]
            proof = "  first\n  | rfl\n  | " + " <;> ".join([*cases, f"simp [{fn}, *]"])
        chunks.append(statement + proof)
    audit = ["#eval show Lean.MetaM Unit from do"]
    for spec in lex["rules"]:
        name = "equiv_" + spec["id"]
        audit.append(
            f'  IO.println ("AX {name} " ++ (Lean.toJson ((← Lean.collectAxioms ``{name}).map (·.toString))).compress)'
        )
    chunks.extend(["\n".join(audit), "end FactoryChecks"])
    return "\n\n".join(chunks) + "\n"


def samples(spec, record, loop):
    """Include both sides of every numeric literal, plus the reviewed examples."""
    seed = [tuple(x["args"]) for x in spec["examples"]]
    nums = {0, 1, 2, 3, 4, 5, 6, 99999, 100000, 100001} if loop else {0, 1}
    for atom, _, _ in record["decisions"]:
        if atom[0] != "var" and atom[2][0] == "nat":
            k = atom[2][1]
            nums.update((max(0, k - 1), k, k + 1))
    axes = [
        (False, True) if a["type"] == "Bool" else sorted(nums) for a in spec["inputs"]
    ]
    candidates = itertools.islice(itertools.product(*axes), 2048)
    return list(dict.fromkeys(itertools.chain(seed, candidates)))


def execute(work, scope, lex, records, loop):
    """Check the actual definition on the example grid using the Lean interpreter."""
    commands = [
        "import Design",
        "set_option maxRecDepth 16384",
        "set_option maxHeartbeats 5000000",
        "#eval show IO Unit from do",
    ]
    cases = {}
    for spec in lex["rules"]:
        n = spec["name"]
        r = records[n]
        matrix = samples(spec, r, loop)
        cases[n] = matrix
        args = arguments(spec)
        typ = " × ".join(a["type"] for a in spec["inputs"])
        pattern = (
            "(" + ", ".join(args.split()) + ")" if len(spec["inputs"]) > 1 else args
        )
        items = ",\n    ".join(
            "(" + ", ".join(map(cnl.key, row)) + ")" for row in matrix
        )
        commands.extend(
            [
                f"  let inputs : Array ({typ}) := #[{items}]",
                f"  for {pattern} in inputs do",
                f'    IO.println ("CASE {n} " ++ toString ({scope}.{n} {args}))',
            ]
        )
    (work / "Examples.lean").write_text("\n".join(commands) + "\n", encoding="utf8")
    values = {n: [] for n in cases}
    for line in lean(work, "Examples.lean").splitlines():
        if line.startswith("CASE "):
            _, name, result = line.split()
            values[name].append(result)
    for spec in lex["rules"]:
        name = spec["name"]
        record = records[name]
        decoded = cnl.parse(record["sentences"], spec)
        pairs = list(zip(cases[name], values[name], strict=True))
        for inputs, expected in pairs:
            actual = cnl.run(
                decoded, dict(zip(arguments(spec).split(), inputs, strict=True))
            )
            require(
                expected == actual,
                f"{name} {inputs}: Lean={expected}, document={actual}",
            )
        record["examples"] = pairs[: len(spec["examples"])]
        record["comparisons"] = len(pairs)
        record["observations_sha256"] = digest(encode(pairs))


def verify(source, lex=None, reviewed=None):
    """The source is authoritative. The glossary cannot supply a missing Lean condition."""
    loop = lex is None
    scope = "LeanRein.LoopGuards" if loop else SCOPE
    with TemporaryDirectory(prefix="factory-spec-") as directory:
        work = Path(directory)
        records = extract(work, source, scope)
        if loop:
            from loopguards import describe

            lex, extra = describe(records, source)
        else:
            glossary(lex)
            require(
                set(records) == {s["name"] for s in lex["rules"]},
                "Lean と用語辞書の宣言が一致しません",
            )
            for n, r in records.items():
                require(r["kind"] == "def", "未対応の宣言 " + n)
                r.update(unpack(r))
                del r["expr"]
                r["included"] = True
            extra = {}
        for spec in lex["rules"]:
            name = spec["name"]
            r = records[name]
            expected = [(a["name"], a["type"]) for a in spec["inputs"]]
            require(
                list(r["args"].items()) == expected,
                f"{name} の型または引数の順序が変わりました",
            )
            rows = cnl.from_expr(r["body"], spec)
            text = cnl.sentences(rows, spec)
            require(cnl.parse(text, spec) == rows, name + " の読み戻しに失敗しました")
            if reviewed is not None:
                require(
                    rows == reviewed[name], name + " が確認済みの判定と一致しません"
                )
            if not loop:
                check_examples(rows, spec)
            r.update(id=spec["id"], decisions=rows, sentences=text)
        proof = proof_file(scope, lex, records)
        (work / "Equivalence.lean").write_text(proof, encoding="utf8")
        audits = {}
        for line in lean(work, "Equivalence.lean").splitlines():
            if line.startswith("AX "):
                _, ident, raw = line.split(" ", 2)
                deps = sorted(json.loads(raw))
                require(set(deps) <= AXIOMS, "unexpected axiom in " + ident)
                audits[ident] = deps
        require(
            set(audits) == {"equiv_" + s["id"] for s in lex["rules"]},
            "missing equivalence theorem",
        )
        execute(work, scope, lex, records, loop)
    trace = {
        "format": 1,
        "namespace": scope,
        "toolchain": TOOLCHAIN,
        "source_sha256": digest(source),
        "glossary_sha256": digest(encode(lex)),
        "proof_sha256": digest(proof.encode()),
        "records": records,
        "proof_axioms": audits,
        **extra,
    }
    return lex, trace, proof
