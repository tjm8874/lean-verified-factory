"""Read elaborated Lean terms, preserving typeclass instances at the translation boundary."""

import json
import os
import subprocess
from pathlib import Path

from cnl import require

HERE = Path(__file__).resolve().parent
TOOLCHAIN = "leanprover/lean4:v4.36.0"
AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
NS = "LeanRein.LoopGuards."


def standard_decider(prop, proof):
    if prop[0] in ("LT.lt", "LE.le", "GE.ge", "GT.gt"):
        left, right = prop[-2:]
        if prop[0] in ("GE.ge", "GT.gt"):
            left, right = right, left
        typ = "Nat.decLt" if prop[0] in ("LT.lt", "GT.gt") else "Nat.decLe"
        return proof == [typ, left, right]
    return prop[:2] in (["Eq", ["Bool"]], ["Eq", ["Nat"]]) and proof == [
        "instDecidableEq" + prop[1][0],
        *prop[2:],
    ]


def term(raw, ctx):
    """Reject unfamiliar type-class instances. No source-text rewriting."""
    op, *xs = raw

    def sub(x):
        return term(x, ctx)

    if op == "var":
        require(len(xs) == 1 and 0 <= xs[0] < len(ctx), "invalid variable")
        binder = ctx[-1 - xs[0]]
        require(binder is not None, "dependent proof binder")
        return ("var", binder)
    if op == "OfNat.ofNat" and len(xs) == 3:
        require(
            xs[0] == ["Nat"] and xs[1][0] == "num" and xs[2] == ["instOfNatNat", xs[1]],
            "not a Nat numeral",
        )
        return ("nat", xs[1][1])
    if op in ("Bool.true", "Bool.false") and not xs:
        return ("bool", op == "Bool.true")
    if op in ("LT.lt", "LE.le", "GT.gt", "GE.ge") and len(xs) == 4:
        inst = "instLTNat" if op in ("LT.lt", "GT.gt") else "instLENat"
        require(xs[:2] == [["Nat"], [inst]], "non-standard comparison")
        return (op.split(".")[1], sub(xs[2]), sub(xs[3]))
    if op == "Decidable.decide" and len(xs) == 2 and standard_decider(*xs):
        return sub(xs[0])
    if op == "ite" and len(xs) == 5 and xs[0] in (["Nat"], ["Bool"]):
        require(standard_decider(xs[1], xs[2]), "unrecognized ite instance")
        return ("if", sub(xs[1]), sub(xs[3]), sub(xs[4]))
    if op in ("HAdd.hAdd", "HSub.hSub") and len(xs) == 6:
        name = "Add" if op == "HAdd.hAdd" else "Sub"
        require(
            xs[:4]
            == [["Nat"]] * 3 + [["instH" + name, ["Nat"], ["inst" + name + "Nat"]]],
            "not Nat arithmetic",
        )
        return (name.lower(), sub(xs[-2]), sub(xs[-1]))
    if op == "Eq" and len(xs) == 3 and xs[0] in (["Bool"], ["Nat"]):
        return ("eq", sub(xs[1]), sub(xs[2]))
    if op == "Bool.not" and len(xs) == 1:
        return ("not", sub(xs[0]))
    if op in ("Bool.and", "Bool.or", "And", "Or") and len(xs) == 2:
        return (op.split(".")[-1].lower(), sub(xs[0]), sub(xs[1]))
    if op.startswith(NS):
        return ("call", op[len(NS) :], *(sub(y) for y in xs))
    raise ValueError("unsupported term or instance: " + op)


def unpack(record):
    e = record["expr"]
    ctx, args, premises = [], {}, []
    binder = "lambda" if record["kind"] == "def" else "forall"
    while e[0] == binder:
        _, name, ty, e = e
        if ty in (["Nat"], ["Bool"]):
            require(name not in args, "unmapped binder " + name)
            ctx.append(name)
            args[name] = ty[0]
        else:
            require(binder == "forall", "unsupported binder type " + str(ty))
            premises.append(term(ty, ctx))
            ctx.append(None)
    return {"args": args, "assumptions": premises, "body": term(e, ctx)}


def lean(work, *args):
    env = dict(
        os.environ,
        ELAN_TOOLCHAIN=TOOLCHAIN,
        LEAN_PATH=str(work),
        LEAN_SRC_PATH=str(work),
    )
    p = subprocess.run(
        ["lean", "-DwarningAsError=true", *args],
        env=env,
        cwd=work,
        capture_output=True,
        text=True,
        timeout=90,
        check=False,
    )
    if p.returncode:
        raise ValueError("Lean failed\n" + (p.stdout + p.stderr)[-2200:])
    return p.stdout


def extract(work, source, scope):
    version = TOOLCHAIN.rsplit(":v", 1)[1]
    require(
        lean(work, "--version").startswith(f"Lean (version {version},"),
        f"Lean {version} が必要です",
    )
    (work / "Design.lean").write_bytes(source)
    tool = (HERE / "Extract.lean").read_text(encoding="utf8")
    require(scope in ("FactoryRules", "LeanRein.LoopGuards"), "invalid namespace")
    (work / "Extract.lean").write_text(
        tool.replace("__SPEC_NAMESPACE__", scope), encoding="utf8"
    )
    lean(work, "-o", "Design.olean", "Design.lean")
    lines = lean(work, "Extract.lean").splitlines()
    data = [json.loads(line[5:]) for line in lines if line.startswith("DOC1 ")]
    require(data, "missing declarations in " + scope)
    data.sort(key=lambda r: (r["start"], r["name"]))
    records = {}
    for item in data:
        name = item["name"].removeprefix(scope + ".")
        require(
            name not in records and item["kind"] in ("def", "theorem"),
            "unexpected declaration " + name,
        )
        item["axioms"].sort()
        require(set(item["axioms"]) <= AXIOMS, "unaudited axiom in " + name)
        records[name] = item
    return records
