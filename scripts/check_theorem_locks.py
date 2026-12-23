#!/usr/bin/env python3
"""Theorem Proposition Lock & Receipt Verifier (Gate 1 / Release).

Prevents silent theorem weakening (P2/P5/P6) by locking exact normalized
theorem statements (`theorem_locks.json`) and generating/validating structured
verification receipts (`receipt.v1.json`) with explicit `proven` / `assumed` /
`unproven` accounting.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path


def statement_sha256(sig: str) -> str:
    """Hash the parser's normalized tokens. Literal whitespace is significant."""
    return hashlib.sha256(sig.encode("utf-8")).hexdigest()


def parse_theorems(sources: dict[str, str]) -> dict[str, list[dict]]:
    """Parse an immutable batch as data, using only the trusted helper's grammar."""
    helper = Path(__file__).resolve().with_name("theorem_signatures.lean")
    with tempfile.TemporaryDirectory(prefix="factory-locks-") as tmp:
        batch = Path(tmp) / "sources.json"
        batch.write_text(json.dumps(list(sources.items()), ensure_ascii=False), encoding="utf-8")
        env = dict(os.environ, FACTORY_LOCK_INPUT=str(batch))
        env.pop("LEAN_PATH", None)
        try:
            proc = subprocess.run(
                ["lean", str(helper)], cwd=tmp, env=env, capture_output=True, text=True,
                timeout=120, check=False,
            )
        except (OSError, subprocess.TimeoutExpired) as exc:
            raise ValueError(f"Lean parser unavailable: {exc}") from exc
    if proc.returncode:
        raise ValueError(f"Lean parser failed: {(proc.stdout or proc.stderr)[-600:].strip()}")
    rows = json.loads(proc.stdout, object_pairs_hook=_unique_fields)
    if not isinstance(rows, list) or len(rows) != len(sources):
        raise ValueError("Incomplete Lean file inventory")
    files = {}
    for (rel, src), row in zip(sources.items(), rows):
        if not isinstance(row, dict) or row.get("file") != rel or not isinstance(row.get("declarations"), list):
            raise ValueError(f"Invalid Lean file entry for {rel}")
        size = len(src.encode("utf-8"))
        end = 0
        for d in row["declarations"]:
            if not isinstance(d, dict) or any(
                not isinstance(d.get(field), str) or not d[field].strip() for field in ("name", "signature")
            ):
                raise ValueError(f"Invalid Lean declaration in {rel}")
            a, b = d.get("proof_start"), d.get("proof_end")
            if type(a) is not int or type(b) is not int or not end <= a < b <= size:
                raise ValueError(f"Unknown Lean proof boundary in {rel}")
            end = b
        files[rel] = row["declarations"]
    return files


def extract_theorem_signatures(root: Path) -> dict[str, dict]:
    """Extract the complete binder and type syntax of each theorem or lemma."""
    sources = {
        fp.relative_to(root).as_posix(): fp.read_text(encoding="utf-8")
        for fp in sorted(root.rglob("*.lean"))
        if ".lake" not in fp.parts and fp.name != "lakefile.lean"
    }
    out = {}
    for rel, declarations in parse_theorems(sources).items():
        for decl in declarations:
            name, sig = decl["name"], decl["signature"]
            if name in out:
                raise ValueError(f"Ambiguous theorem name in lock inventory: {name}")
            out[name] = {"file": rel, "signature": sig, "sha256": statement_sha256(sig)}
    return out


def _compiled_graph(root: Path, found: dict, entry: str, *, nat_max=4, budget=125) -> list[str]:
    """Opt-in for trusted Lake projects with source roots at spec_dir."""
    from check_lean_axioms import audit_lean_dir, lean_module_names

    if audit_lean_dir(root, set())["status"] != "PASS":
        raise ValueError("closure source audit failed")
    mods = lean_module_names(root, [])
    if any(not re.fullmatch(r"[\w.']+", m) for m in mods):
        raise ValueError("unsupported module path in closure")
    targets = []
    for name, info in found.items():
        module = ".".join(Path(info["file"]).with_suffix("").parts)
        if module not in mods or not re.fullmatch(r"[\w.']+", name):
            raise ValueError("unsupported closure target")
        targets.append(f'("{name}", `{mods[module]})')
    code = "\n".join("import " + m for m in mods.values()) + "\n"
    code += Path(__file__).with_name("definition_closure.lean").read_text()
    if entry == "reviewGraph":
        if type(nat_max) is not int or type(budget) is not int or not (0 <= nat_max <= 1000 and 1 <= budget <= 10000):
            raise ValueError("invalid Nat search limits")
        code += Path(__file__).with_name("review_questions.lean").read_text()
        entry = f"reviewGraph {nat_max} {budget}"
    names = ", ".join("`" + m for m in mods.values())
    code += f"\n#eval {entry} #[{names}] #[{', '.join(targets)}]\n"
    # Refresh even if a previous build succeeded before the source changed.
    for cmd, stdin in [(["lake", "build", *mods], None), (["lake", "env", "lean", "--stdin"], code)]:
        try:
            proc = subprocess.run(cmd, check=False, cwd=root, input=stdin, capture_output=True, text=True, timeout=300)
        except (OSError, subprocess.TimeoutExpired) as exc:
            raise ValueError("closure tooling unavailable") from exc
        if proc.returncode:
            raise ValueError("closure elaboration failed: " + (proc.stdout + proc.stderr)[-700:])
    return proc.stdout.splitlines()


def proof_dependencies(root: Path, found: dict) -> dict:
    """Follow compiled theorem/definition bodies, keeping opaque nodes terminal."""
    nodes, kinds, roots, required_axioms, symbols = {}, {}, {}, {}, set()
    done = []
    for line in _compiled_graph(root, found, "proofGraph"):
        tag, _, payload = line.partition(" ")
        if tag == "DEP_ROOT":
            key, name = json.loads(payload)
            if key in roots:
                raise ValueError("duplicate proof target")
            roots[key] = name
        elif tag == "DEP_NODE":
            name, kind, symbol, spec, body, axioms = json.loads(payload)
            if name in kinds:
                raise ValueError("duplicate proof node")
            kinds[name] = kind
            nodes[name] = (spec, body)
            if axioms:
                required_axioms[name] = axioms
            if symbol:
                symbols.add(name)
        elif tag == "DEP_IMPORT":
            name, kind, axioms = json.loads(payload)
            if name in kinds:
                raise ValueError("duplicate proof import")
            kinds[name] = kind
            required_axioms[name] = axioms
        elif tag == "DEP_DONE":
            done.append(int(payload))
    if not nodes or done != [len(nodes)] or roots.keys() != found.keys() or not set(roots.values()) <= nodes.keys():
        raise ValueError("incomplete proof graph")
    if any(x not in kinds for spec, body in nodes.values() for x in spec + body):
        raise ValueError("dangling proof edge")

    def walk(edges, proof):
        stack, seen = list(edges), set()
        while stack:
            n = stack.pop()
            if n in seen:
                continue
            seen.add(n)
            if n in nodes:
                spec, body = nodes[n]
                if not proof:
                    stack.extend(spec)
                if proof or kinds[n] == "definition":
                    stack.extend(body)
        return seen

    exercised = set()
    for n, (_, body) in nodes.items():
        if kinds[n] == "theorem":
            exercised.update(walk(body, True) - {n})

    impact, records = {}, {}
    for key, n in sorted(roots.items()):
        spec, body = nodes[n]
        deps = walk(body, True) - {n}
        axioms = {a for d in deps for a in required_axioms.get(d, ())}
        axioms.update(d for d in deps if kinds[d] == "axiom")
        for dep in sorted(deps | axioms):
            if dep in axioms or kinds[dep] in ("theorem", "opaque"):
                impact.setdefault(dep, []).append(key)
        records[key] = {
            "declaration": n,
            "spec_deps": sorted(walk(spec, False)),
            "proof_deps": sorted(set(body)),
            "proof_used_theorems": sorted(d for d in deps if kinds[d] == "theorem"),
            "proof_used_axioms": sorted(axioms),
            "proof_used_opaques": sorted(d for d in deps if kinds[d] == "opaque"),
        }
    return {
        "theorems": records,
        "assumption_impact": {n: {"count": len(keys), "theorems": keys}
                              for n, keys in sorted(impact.items())},
        "unexercised_spec_symbols": sorted(symbols - exercised),
    }


def definition_closures(root: Path, found: dict) -> dict[str, str]:
    rows = {key: {} for key in found}
    for line in _compiled_graph(root, found, "lockGraph"):
        if line.startswith("LOCK_ROW "):
            key, decl, typ, body = json.loads(line[9:])
            if key not in rows or decl in rows[key]:
                raise ValueError("invalid closure output")
            rows[key][decl] = [typ, body]
    if not all(rows.values()):
        raise ValueError("incomplete closure output")
    return {key: statement_sha256(json.dumps(row, sort_keys=True, separators=(",", ":")))
            for key, row in rows.items()}


def _unique_fields(pairs):
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"Duplicate lock field: {key}")
        obj[key] = value
    return obj


def read_locks(path: Path) -> dict:
    data = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=_unique_fields)
    if not isinstance(data, dict) or not data:
        raise ValueError("Expected a nonempty lock object")
    return data


def _names(values: list) -> set[str]:
    if not values or any(not isinstance(x, str) or not x or x != x.strip() for x in values):
        raise ValueError("Missing or invalid theorem name in locks")
    if len(set(values)) != len(values):
        raise ValueError("Duplicate theorem in locks")
    return set(values)


def _entries(data: dict) -> list[dict]:
    if data.get("schema_version", "theorem_locks.v1") != "theorem_locks.v1" or "theorems" in data:
        raise ValueError("Unknown or ambiguous theorem lock schema")
    entries = data.get("locks")
    if not isinstance(entries, list) or not all(isinstance(e, dict) for e in entries):
        raise ValueError("Expected theorem_locks.v1 locks array")
    _names([e.get("theorem") for e in entries])
    for entry in entries:
        if "closure_sha256" in entry and (
            not isinstance(entry["closure_sha256"], str)
            or not re.fullmatch(r"[0-9a-f]{64}", entry["closure_sha256"])
        ):
            raise ValueError("Invalid closure hash")
        digest = entry.get("statement_sha256")
        if not isinstance(digest, str) or not re.fullmatch(r"[0-9a-f]{64}", digest):
            raise ValueError(f"Invalid statement hash for {entry['theorem']}")
    return entries


def mutation_scope(root: Path, path: Path) -> set[str]:
    """Use the verifier for v1. Older name selectors are for mutation only."""
    data = read_locks(path)
    if "locks" in data or "schema_version" in data:
        result = verify_locks(root, data)
        if result["status"] != "PASS":
            raise ValueError(f"Invalid mutation locks: {result['findings'][0]}")
        return {e["theorem"] for e in data["locks"]}
    if "theorems" in data and len(data) != 1:
        raise ValueError("Ambiguous mutation selector")
    values = data.get("theorems", data)
    if isinstance(values, dict) and all(isinstance(v, str) for v in values.values()):
        return _names(list(values))
    if isinstance(values, list):
        return _names([x.get("name") if isinstance(x, dict) else x for x in values])
    raise ValueError("Unsupported mutation selector")


def invalid_locks(exc: Exception) -> dict:
    return {
        "status": "FAIL", "locks_checked": 0, "theorems_discovered": 0,
        "violations": 1, "findings": [{"theorem": "-", "rule": "invalid_locks", "detail": str(exc)}],
    }


def verify_locks(root: Path, locks_data: dict, *, proof_deps=False) -> dict:
    try:
        entries = _entries(locks_data)
        found = extract_theorem_signatures(root)
        selected = {e["theorem"]: found[e["theorem"]] for e in entries
                    if "closure_sha256" in e and e["theorem"] in found}
        closures = definition_closures(root, selected) if selected else {}
        if proof_deps:
            graph = proof_dependencies(root, {e["theorem"]: found[e["theorem"]]
                                             for e in entries if e["theorem"] in found})
    except (OSError, ValueError) as exc:
        return invalid_locks(exc)
    violations: list[dict] = []
    checked = 0
    for entry in entries:
        checked += 1
        name = entry["theorem"]
        expected_sha = entry["statement_sha256"]
        if name not in found:
            violations.append({"theorem": name, "rule": "missing_theorem", "detail": "Locked theorem not found"})
        elif "file" in entry and entry["file"] != found[name]["file"]:
            violations.append({"theorem": name, "rule": "file_drift", "detail": found[name]["file"]})
        elif found[name]["sha256"] != expected_sha:
            violations.append({
                "theorem": name,
                "rule": "signature_drift",
                "expected_sha256": expected_sha,
                "actual_sha256": found[name]["sha256"],
                "actual_signature": found[name]["signature"],
            })
        elif name in closures and closures[name] != entry["closure_sha256"]:
            violations.append({"theorem": name, "rule": "closure_drift",
                               "expected_sha256": entry["closure_sha256"], "actual_sha256": closures[name]})
    return {
        "status": "PASS" if not violations else "FAIL",
        "locks_checked": checked,
        **({"proof_graph": graph} if proof_deps else {}),
        "theorems_discovered": len(found),
        "violations": len(violations),
        "findings": violations,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify or generate theorem proposition locks (theorem_locks.json).")
    parser.add_argument("spec_dir", help="Root directory containing .lean files")
    parser.add_argument("--locks", required=True, help="Path to theorem_locks.json")
    parser.add_argument("--closure", action="store_true", help="Require trusted Lake definition closures")
    parser.add_argument("--proof-deps", action="store_true", help="Include the compiled proof graph in --json verification")
    parser.add_argument("--generate", action="store_true", help="Generate/overwrite locks file from current spec_dir")
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--review", action="store_true", help="Trusted Lake semantic locks and proof budgets")
    parser.add_argument("--review-nat-max", type=int, default=4)
    parser.add_argument("--review-budget", type=int, default=125)
    parser.add_argument("--review-sha256", help="Independent digest of the reviewed lock file")
    parser.add_argument("--compress", metavar="THEOREM", help="Try a verified shorter proof in a private copy")
    args = parser.parse_args()
    if args.review:
        if args.closure or args.proof_deps or (args.generate and (args.compress or args.review_sha256)):
            parser.error("review generation, validation and syntax locks are separate modes")
        if not args.generate and not args.review_sha256:
            parser.error("--review requires --review-sha256 for verification")
        from theorem_review import review_cli
        return review_cli(args)
    if args.compress or args.review_sha256:
        parser.error("--compress and --review-sha256 require --review")

    if args.proof_deps and (args.generate or not args.json):
        parser.error("--proof-deps requires --json verification")
    root = Path(args.spec_dir)
    locks_path = Path(args.locks)
    if args.generate:
        try:
            found = extract_theorem_signatures(root)
            closures = definition_closures(root, found) if args.closure else {}
            if not found:
                raise ValueError("No lockable theorems found")
        except (OSError, ValueError) as exc:
            print(f"Cannot generate theorem locks: {exc}", file=sys.stderr)
            return 1
        payload = {
            "schema_version": "theorem_locks.v1",
            "locks": [
                {
                    "theorem": name,
                    "file": info["file"],
                    "signature": info["signature"],
                    "statement_sha256": info["sha256"],
                    **({"closure_sha256": closures[name]} if args.closure else {}),
                }
                for name, info in sorted(found.items())
            ],
        }
        locks_path.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        print(f"Wrote {len(found)} theorem locks to {locks_path}")
        return 0

    try:
        data = read_locks(locks_path)
        if args.closure and any("closure_sha256" not in e for e in _entries(data)):
            raise ValueError("Missing required closure")
        res = verify_locks(root, data, proof_deps=args.proof_deps)
    except (OSError, ValueError) as exc:
        res = invalid_locks(exc)
    if args.json:
        print(json.dumps(res, ensure_ascii=False, indent=2))
    else:
        if res["status"] == "PASS":
            print(f"THEOREM LOCKS PASS ({res['locks_checked']} locked theorems verified)")
        else:
            print(f"THEOREM LOCKS FAIL ({res['violations']} violations):")
            for f in res["findings"]:
                print(f"  [{f['rule']}] {f['theorem']} {f.get('detail', '')}")
    return 0 if res["status"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
