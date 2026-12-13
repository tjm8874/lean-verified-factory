"""Generate, extract, prove and exercise the shared scalar and reservation examples."""
from itertools import product
from pathlib import Path
import shutil

from go_roundtrip import ROOT, compile_lean, extract, generate, hashes, prove, reject_bridge, require, run

POLICY = "policy/policy_gen.go"
MODEL = "Factory/Gen/Policy.lean"
SHARED = ("Rules.lean", "Emit.lean", "lib.rs", "vectors.txt", POLICY)
EXTRA = ("Model.lean", "main.rs")
SCALAR = ("Factory.add_exact", "Factory.fits_exact", "Factory.remaining_exact",
          "Factory.add_contract", "Factory.fits_contract")
RESERVATION = ("accept_exact", "advance_exact", "balance_exact", "step_exact",
               "rejected", "reserve", "terminal", "once", "confirm", "unknown", "close")
CHANGES = {
    "roundtrip": [("fits", "return x <= y", "return x < y", "Fits")],
    "reservation": [("boundary", "x <= y", "x < y", "Accept"),
                    ("auth", "&& a)", "&& true)", "Accept"),
                    ("debit", "if charge", "if !charge", "Balance"),
                    ("closed", "s == 1", "s == 2", "Accept")],
}


def matrix(stateful):
    # Lock the boundary domain independently of the Lean emitter, never its decisions.
    flags = ("false", "true")
    if stateful:
        amounts = (0, 1, 2, 3, 2**31 - 1, 2**31, 2**32 - 2, 2**32 - 1)
        rows = product((0, 1, 2, 3, 2**32 - 1), amounts, amounts, flags, flags)
    else:
        words = (0, 1, 2, 65535, 65536, 2**31 - 1, 2**31, 2**32 - 2, 2**32 - 1)
        rows = product(words, repeat=2)
    return {" ".join(map(str, row)) for row in rows}


def valid_output(row, stateful):
    fields = row.split()
    if len(fields) != 3 or fields.pop(0 if stateful else 1) not in ("true", "false"):
        return False
    return all(x.isascii() and x.isdecimal() and len(x) <= 10 and int(x) < 2**32 and str(int(x)) == x
               for x in fields)


def oracle(vectors, stateful):
    width = 5 if stateful else 2
    rows = [line.split() for line in vectors.splitlines()]
    values = {" ".join(r[:width]): " ".join(r[width:]) for r in rows}
    require(len(rows) == len(values) and set(values) == matrix(stateful), "incomplete or duplicate inputs")
    require(all(valid_output(v, stateful) for v in values.values()), "invalid oracle output")
    return values


def differences(d, values):
    run(d, "go", "build", "-mod=readonly", "-trimpath", "-o", "go-probe", ".")
    result = run(d, "./go-probe", data="\n".join(values) + "\n")
    (d / "native.txt").write_text(result)
    rows = result.splitlines()
    require(len(rows) == len(values), "missing or extra probe output")
    stateful = len(next(iter(values)).split()) == 5
    require(all(valid_output(row, stateful) for row in rows), "malformed probe output")
    return [[k, v, got] for (k, v), got in zip(values.items(), rows, strict=True) if v != got]


def retry(d, values):
    state, left = "0", "3"
    trace = []
    for commit in ("false", "false", "true", "true"):
        key = f"{state} 1 {left} true {commit}"
        got = run(d, "./go-probe", data=key + "\n").splitlines()
        require(got == [values[key]], f"retry failed: {key}")
        _, state, left = got[0].split()
        trace.append([key, got[0]])
    return trace


def mutation(d, lib, values, label, old, new, symbol):
    trial = d / label
    (trial / "policy").mkdir(parents=True)
    for name in ("go.mod", "main.go", "Rules.lean", "Bridge.lean", "Model.lean"):
        if (d / name).exists():
            shutil.copyfile(d / name, trial / name)
    code = (d / POLICY).read_text()
    require(code.count(old) == 1, f"{label}: mutation site changed")
    (trial / POLICY).write_text(code.replace(old, new))
    for module in ("Rules", "Model"):
        if (trial / (module + ".lean")).is_file():
            compile_lean(trial, lib, module)
    extract(trial, lib, trial / "policy", "Factory")
    reject_bridge(trial, lib, "Policy." + symbol, trial / "failure.log")
    diffs = differences(trial, values)
    require(diffs, f"{label} survived native replay")
    return {"symbol": symbol, "mismatches": len(diffs), "witness": diffs[0],
            "sha256": hashes(trial, [POLICY, MODEL, "failure.log", "native.txt"])}


def verify(d: Path, lib):
    stateful = d.name == "reservation"
    source = ROOT / "examples" / d.name
    (d / "policy").mkdir(parents=True)
    (d / "go.mod").write_text(f"module example.org/{d.name}\n\ngo 1.24\n")
    for name in ("Rules.lean", "Bridge.lean", "Emit.lean", "main.go.in"):
        shutil.copyfile(source / name, d / name)
    compile_lean(d, lib, "Rules")
    model_log = ""
    generated = [POLICY, "lib.rs"]
    if stateful:
        for name in ("Model.lean", "main.rs.in"):
            shutil.copyfile(source / name, d / name)
        model_log = compile_lean(d, lib, "Model")
        generated.extend(["main.go", "main.rs"])
    else:
        shutil.copyfile(d / "main.go.in", d / "main.go")
    values = oracle(generate(d, lib, d, generated), stateful)
    extract(d, lib, d / "policy", "Factory")
    names = RESERVATION if stateful else SCALAR
    proofs = prove(d, lib, names, names[:3], model_log)
    diffs = differences(d, values)
    require(not diffs, f"Go disagrees with Lean: {diffs[:1]}")
    trace = retry(d, values) if stateful else []
    files = (*SHARED, *(EXTRA if stateful else ()), "Bridge.lean", "main.go", MODEL,
             "native.txt", "axioms.txt", "proof.ndjson", "con-ron.log")
    original = hashes(d, files)
    negatives = {change[0]: mutation(d, lib, values, *change) for change in CHANGES[d.name]}
    require(hashes(d, files) == original, f"{d.name} baseline modified")
    return {**proofs, "native_vectors": len(values), "retry_steps": trace,
            "mutations": negatives, "sha256": original}
