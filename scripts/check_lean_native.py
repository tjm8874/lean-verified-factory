#!/usr/bin/env python3
"""Build a reviewed Lean executable and check the proof, compiler IR and CLI together."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
from pathlib import Path

import check_lean_axioms

TOOLCHAIN = "leanprover/lean4:v4.36.0"
AUDITOR = Path(__file__).with_name("lean_native_audit.lean")
MANIFEST = "lean-native.json"
NAME = r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*"
ID = r"[A-Za-z0-9_][A-Za-z0-9_-]*"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def snapshot(src: Path, dest: Path | None = None, *, app=False) -> dict[str, str]:
    """Hash exactly the bytes copied. Never import the checkout's build cache."""
    require(src.is_dir() and not src.is_symlink(), f"expected a directory: {src}")
    files = {}

    def visit(folder):
        for path in sorted(folder.iterdir()):
            if path.name in {".git", ".lake", ".DS_Store", "__pycache__"}:
                continue
            key = path.relative_to(src).as_posix()
            if app and key == "vendor":
                continue
            require(not path.is_symlink(), f"symlink in sources: {key}")
            if path.is_dir():
                visit(path)
                continue
            if (
                app
                and path.suffix != ".lean"
                and key not in {"lakefile.toml", "lean-toolchain", MANIFEST}
            ):
                continue
            require(path.is_file(), f"expected a regular file: {key}")
            data = path.read_bytes()
            files[key] = digest(data)
            if dest:
                target = dest / key
                target.parent.mkdir(exist_ok=True, parents=True)
                target.write_bytes(data)

    visit(src)
    require(files, f"no source files in {src}")
    return files


def tree_hash(files: dict[str, str]) -> str:
    return digest(json.dumps(files, sort_keys=True, separators=(",", ":")).encode())


def unique_keys(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f"duplicate JSON field: {key}")
        result[key] = value
    return result


def fields(obj, required, optional=()):
    require(
        isinstance(obj, dict) and set(required) <= obj.keys() <= set(required) | set(optional),
        f"expected fields {required}, optional {optional}",
    )


def text(value, pattern=None):
    require(
        isinstance(value, str)
        and "\0" not in value
        and (pattern is None or re.fullmatch(pattern, value)),
        f"invalid string: {value!r}",
    )
    value.encode("utf-8")
    return value


def parse_manifest(raw: bytes) -> dict:
    doc = json.loads(raw.decode(), object_pairs_hook=unique_keys)
    fields(doc, ("schema", "target", "module", "rules", "probes"), ("dependencies",))
    require(type(doc["schema"]) is int and doc["schema"] == 1, "expected schema 1")
    text(doc["target"], ID)
    text(doc["module"], NAME)

    def rows(key, minimum):
        data = doc.get(key, [])
        require(isinstance(data, list) and len(data) >= minimum, f"invalid or missing {key}")
        return data

    deps = set()
    for dep in rows("dependencies", 0):
        fields(dep, ("name", "path", "sha256", "boundary"))
        name = text(dep["name"], ID)
        require(
            name not in deps and dep["path"] == f"vendor/{name}",
            "invalid dependency path or duplicate",
        )
        deps.add(name)
        text(dep["sha256"], r"[0-9a-f]{64}")
        require(text(dep["boundary"]).strip(), "describe the trusted dependency boundary")

    links = set()
    for item in rows("rules", 1):
        fields(item, ("rule", "caller", "theorems"))
        pair = text(item["rule"], NAME), text(item["caller"], NAME)
        require(pair[0] != pair[1] and pair not in links, "invalid or duplicate rule/caller pair")
        links.add(pair)
        names = item["theorems"]
        require(
            isinstance(names, list) and names and len({text(n, NAME) for n in names}) == len(names),
            "invalid or duplicate theorems",
        )

    ids, outcomes = set(), set()
    for item in rows("probes", 2):
        fields(item, ("id", "args", "stdout"), ("stdin", "stderr", "exit", "session"))
        name = text(item["id"], ID)
        require(name not in ids, f"duplicate probe: {name}")
        ids.add(name)
        if "session" in item:
            text(item["session"], ID)
        require(isinstance(item["args"], list), f"invalid args: {name}")
        for arg in item["args"]:
            text(arg)
        text(item.setdefault("stdin", ""))
        code = item.setdefault("exit", 0)
        require(type(code) is int and 0 <= code <= 255, f"invalid exit: {name}")
        outcomes.add((code, text(item["stdout"]), text(item.setdefault("stderr", ""))))
    require(
        len(outcomes) > 1 and any(code == 0 for code, *_ in outcomes),
        "need distinct observable outcomes including a successful probe",
    )
    return doc


def prepare(project: Path, work: Path) -> tuple[dict, dict]:
    inputs = snapshot(project, work, app=True)
    require("lakefile.lean" not in inputs, "use a declarative lakefile.toml")
    require((work / "lean-toolchain").read_text().strip() == TOOLCHAIN, f"expected {TOOLCHAIN}")
    doc = parse_manifest((work / MANIFEST).read_bytes())
    lake = tomllib.loads((work / "lakefile.toml").read_text())
    # Restrict the first-party package to a normal source layout. In particular a
    # root, source, build or link override must not select files outside this copy.
    fields(
        lake,
        ("name", "lean_exe"),
        (
            "version",
            "defaultTargets",
            "lean_lib",
            "require",
            "description",
            "license",
            "keywords",
            "testDriver",
        ),
    )
    for row in lake.get("lean_lib", []):
        fields(row, ("name",), ("roots", "globs"))
        text(row["name"], NAME)
    for row in lake["lean_exe"]:
        fields(row, ("name",), ("root", "supportInterpreter"))
        text(row["name"], ID)
        text(row.get("root", row["name"]), NAME)
    exe = [row for row in lake["lean_exe"] if row["name"] == doc["target"]]
    require(
        len(exe) == 1 and exe[0].get("root", exe[0]["name"]) == doc["module"],
        "target and root module must match lakefile.toml",
    )
    require(doc["module"].replace(".", "/") + ".lean" in inputs, "missing entry module")
    deps = doc.get("dependencies", [])
    require(
        lake.get("require", []) == [{"name": dep["name"], "path": dep["path"]} for dep in deps],
        "dependency list must exactly match local Lake requirements",
    )
    lexical = check_lean_axioms.audit_lean_dir(work, set())
    require(lexical["status"] == "PASS", f"axiom audit: {lexical['findings'][:3]}")
    require(not (project / "vendor").is_symlink(), "vendor must not be a symlink")
    for dep in deps:
        files = snapshot(project / dep["path"], work / dep["path"])
        require(tree_hash(files) == dep["sha256"], f"dependency digest mismatch: {dep['name']}")
    return doc, inputs


def lake(work, args, *, source=b"", request=None):
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN_", "LAKE_"))}
    env["ELAN_TOOLCHAIN"] = TOOLCHAIN
    if request:
        env["FACTORY_NATIVE_INPUT"] = str(request)
    proc = subprocess.run(
        ["lake", *args],
        cwd=work,
        input=source,
        env=env,
        capture_output=True,
        check=False,
        timeout=600,
    )
    if proc.returncode:
        detail = (proc.stdout + proc.stderr).decode(errors="replace")[-3000:]
        raise ValueError(f"lake {' '.join(args)} failed\n{detail}")
    return proc.stdout


def audit(work: Path, doc: dict, inputs: dict) -> dict:
    """Require the exact requested links and theorem identities in a single Lean report."""
    lib = work / ".lake/build/lib/lean"
    sources = [p.relative_to(lib).with_suffix("") for p in sorted(lib.rglob("*.olean"))]
    require(all(f"{p}.lean" in inputs for p in sources), "compiled module without source")
    modules = [text(".".join(p.parts), NAME) for p in sources]
    require(doc["module"] in modules, "entry module was not built")
    imports = "\n".join(
        f"import {name}" for name in check_lean_axioms.lean_module_names(work, modules).values()
    )
    code = AUDITOR.read_text().replace(
        "namespace FactoryNative", imports + "\nnamespace FactoryNative", 1
    )
    request = work.parent / "request.json"
    vendors = []
    for dep in doc.get("dependencies", []):
        lib = work / dep["path"] / ".lake/build/lib/lean"
        vendors.extend(
            ".".join(p.relative_to(lib).with_suffix("").parts) for p in lib.rglob("*.olean")
        )
    request.write_text(
        json.dumps(
            {
                "module": doc["module"],
                "modules": modules,
                "vendorModules": sorted(vendors),
                "rules": doc["rules"],
            }
        )
    )
    raw = lake(work, ["env", "lean", "--stdin"], source=code.encode(), request=request)
    report = json.loads(raw, object_pairs_hook=unique_keys)
    require(
        isinstance(report, dict)
        and report.get("lean_version") == "4.36.0"
        and report.get("modules") == modules
        and set(report.get("module_counts", {})) == set(modules)
        and sum(report["module_counts"].values()) == report.get("declarations_checked")
        and type(report["declarations_checked"]) is int
        and report["declarations_checked"] > 0,
        "incomplete compiled environment audit",
    )
    for link, row in zip(doc["rules"], report["rules"], strict=True):
        path = row["ir_path"]
        require(
            row["rule"] == link["rule"]
            and row["caller"] == link["caller"]
            and path
            and path[0] == "main"
            and path[-2:] == [link["caller"], link["rule"]]
            and [t["name"] for t in row["theorems"]] == link["theorems"]
            and all(
                t["statement"] and set(t["axioms"]) <= check_lean_axioms.STANDARD_AXIOMS
                for t in row["theorems"]
            ),
            "incomplete rule audit",
        )
    return report


def probes(binary: Path, cases: list[dict], root: Path) -> list[dict]:
    results = []
    sessions = {}
    for case in cases:
        # Never interpolate user-supplied session IDs into filesystem paths.
        work = root / str(len(results))
        if "session" in case:
            work = sessions.setdefault(case["session"], work)
        work.mkdir(parents=True, exist_ok=True)
        proc = subprocess.run(
            [str(binary), *case["args"]],
            input=case["stdin"].encode(),
            cwd=work,
            capture_output=True,
            check=False,
            timeout=30,
        )
        for field, observed, expected in (
            ("exit", proc.returncode, case["exit"]),
            ("stdout", proc.stdout, case["stdout"].encode()),
            ("stderr", proc.stderr, case["stderr"].encode()),
        ):
            require(
                observed == expected,
                f"probe {case['id']} {field}: expected {expected!r}, got {observed!r}"[:1000],
            )
        results.append(
            {
                **case,
                "exit": proc.returncode,
                "stdout": proc.stdout.decode(),
                "stderr": proc.stderr.decode(),
            }
        )
    return results


def verify(project: Path, out: Path) -> dict:
    require(not out.exists() and not out.is_symlink(), "choose a new output directory")
    with tempfile.TemporaryDirectory(prefix="factory-native-") as d:
        root = Path(d).resolve()
        work = root / "source"
        doc, inputs = prepare(project, work)
        target = doc["target"]
        lake(work, ["build", target])
        packages = json.loads((work / "lake-manifest.json").read_bytes())["packages"]
        require(
            sorted((p["name"], p["type"], p.get("dir", "")) for p in packages)
            == sorted((d["name"], "path", d["path"]) for d in doc.get("dependencies", [])),
            "Lake resolved undeclared or non-local packages",
        )
        exe = work / ".lake/build/bin" / target
        require(
            exe.is_file() and not exe.is_symlink() and os.access(exe, os.X_OK),
            "missing native executable",
        )
        binary_hash = digest(exe.read_bytes())
        report = audit(work, doc, inputs)
        require(
            snapshot(work, app=True) == inputs, "application sources changed during verification"
        )
        # Isolate the exact single-file artifact from embedded paths into the build tree.
        staged = root / "bin" / target
        staged.parent.mkdir()
        shutil.copy(exe, staged)
        work.rename(root / "checked-source")
        require(digest(staged.read_bytes()) == binary_hash, "binary changed during audit")
        tested = probes(staged, doc["probes"], root / "probes")
        require(digest(staged.read_bytes()) == binary_hash, "binary changed during probes")
        receipt = {
            "schema": 1,
            "mode": "lean-native",
            "status": "PASS",
            "toolchain": TOOLCHAIN,
            "platform": {"system": platform.system(), "machine": platform.machine()},
            "build": ["lake", "build", target],
            "inputs": inputs,
            "scope": {
                "proof": "named Lean theorems",
                "wiring": "static Lean compiler IR paths",
                "runtime": "listed process probes only",
                "unverified": [
                    "intent",
                    "compiler and runtime",
                    "IO and external dependencies",
                    "per-probe branch coverage",
                ],
            },
            "checker": {
                p.name: digest(p.read_bytes())
                for p in (Path(__file__), AUDITOR, Path(check_lean_axioms.__file__))
            },
            "dependencies": doc.get("dependencies", []),
            "audit": report,
            "binary": {
                "path": f"bin/{target}",
                "sha256": binary_hash,
                "size": staged.stat().st_size,
            },
            "probes": tested,
        }
        # Publish the receipt last. Existing output and a failed run can never supply a pass.
        out.mkdir(parents=True)
        (out / "bin").mkdir()
        published = out / receipt["binary"]["path"]
        shutil.copy(staged, published)
        require(digest(published.read_bytes()) == binary_hash, "binary changed while copying")
        (out / "receipt.json").write_text(
            json.dumps(receipt, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
        )
        return receipt


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument(
        "--project", type=Path, help="trusted Lake project containing lean-native.json"
    )
    mode.add_argument(
        "--hash-dependency", type=Path, help="print SHA-256 of a reviewed vendor tree"
    )
    parser.add_argument("--out", type=Path, help="new directory for receipt.json and bin/<target>")
    args = parser.parse_args(argv)
    if bool(args.project) != bool(args.out):
        parser.error("--out is required only with --project")
    try:
        if args.hash_dependency:
            print(tree_hash(snapshot(args.hash_dependency)))
        else:
            report = verify(args.project, args.out)
            print(
                f"LEAN NATIVE PASS ({len(report['audit']['rules'])} links, "
                f"{len(report['probes'])} probes): {args.out / 'receipt.json'}"
            )
        return 0
    except (ValueError, OSError, KeyError, TypeError, subprocess.TimeoutExpired) as exc:
        print(f"LEAN NATIVE FAIL: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
