"""Kernel replay of untrusted layer maxima or infeasibility claims (#79)."""

import argparse
import os
import subprocess
import tempfile
from pathlib import Path

from requirement_data import digest, encoded, exact, pinned_json, read_json, require, write_new

PROJECT = Path(__file__).resolve().parents[1] / "examples/layer-certificate"


def natural(value):
    require(type(value) is int and 0 <= value < 2**64, "expected uint64")
    return value


def parameters(formula):
    exact(formula, "minimum layers price available")
    return tuple(natural(formula[key]) for key in ("minimum", "layers", "price", "available"))


def propose(formula):
    minimum, n, p, a = parameters(formula)
    k = min(n, a // p) if p else n
    return {"maximum": k} if minimum <= k else {"unsat": True}


def statement(i, formula, cert):
    args = ", ".join(map(str, parameters(formula)))
    if cert == {"unsat": True} and cert["unsat"] is True:
        proof = ".unsat"
    else:
        exact(cert, "maximum")
        proof = f"(.maximum {natural(cert['maximum'])})"
    return (f"theorem result{i} : claim ⟨{args}⟩ {proof} := "
            "checkCert_sound _ _ (by decide)\n")


def replay(formulas, certificates):
    require(type(formulas) is list and type(certificates) is list and
            0 < len(formulas) == len(certificates) <= 256, "certificate cardinality")
    source = (PROJECT / "LayerCert.lean").read_text() + "\nopen LayerCert\n"
    source += "".join(statement(i, f, c) for i, (f, c) in enumerate(zip(formulas, certificates)))
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "Replay.lean").write_text(source)
        (root / "lean-toolchain").write_bytes((PROJECT / "lean-toolchain").read_bytes())
        for cmd in (["lean", "-DmaxHeartbeats=200000", "-o", "Replay.olean", "Replay.lean"],
                    ["leanchecker", "Replay"]):
            proc = subprocess.run(cmd, cwd=root, env=dict(os.environ, LEAN_PATH=tmp),
                                  text=True, capture_output=True, timeout=60)
            require(proc.returncode == 0, (proc.stdout + proc.stderr)[-1000:])
    return {"checked": len(formulas), "proof_sha256": digest(source.encode())}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("formulas", type=Path)
    parser.add_argument("certificates", type=Path)
    parser.add_argument("--sha256", required=True, help="trusted formula file pin")
    parser.add_argument("--propose", action="store_true")
    args = parser.parse_args()
    formulas = pinned_json(args.formulas, args.sha256)
    if args.propose:
        write_new(args.certificates, encoded([propose(f) for f in formulas]))
    print(replay(formulas, read_json(args.certificates)))


if __name__ == "__main__":
    main()
