#!/usr/bin/env python3
"""Export the public Lean surface from a Git commit in a job without private records.

Use a trusted checkout of THIS script. Lean can run metaprograms: run the exporter in
an isolated, unprivileged worker, separate from both approval and ledger services.
"""

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path, PurePosixPath

from check_lean_axioms import STANDARD_AXIOMS, audit_lean_dir, lean_module_names
from requirement_data import digest, encoded, exact, read_json, require, write_new

TOOLCHAIN = "leanprover/lean4:v4.36.0"
SCAN = """import Lean
{imports}
open Lean Meta
#eval show MetaM Unit from do
  let env ← getEnv
  for mod in #[{names}] do
    let some idx := env.getModuleIdx? mod | throwError "missing module"
    let defs := env.header.moduleData[idx.toNat]!.constants
    let mut hidden := 0
    let mut records := #[]
    for ci in defs do
      if ci.name.isInternal || isPrivateName ci.name then
        hidden := hidden + 1
        continue
      let kind := match ci with
        | .defnInfo _ => "def"
        | .thmInfo _ => "theorem"
        | _ => "other"
      let pos ← findDeclarationRanges? ci.name
      let bounds := pos.map (fun p => [p.range.pos.line, p.range.endPos.line])
      let typ ← ppExpr ci.type
      let ax ← collectAxioms ci.name
      records := records.push (Json.mkObj [
        ("name", toJson ci.name.toString), ("kind", toJson kind),
        ("lines", toJson bounds), ("type", toJson typ.pretty),
        ("axioms", toJson (ax.map (·.toString)))])
    IO.println ("SURFACE " ++ (Json.mkObj [
      ("module", toJson mod.toString), ("total", toJson defs.size),
      ("internal", toJson hidden), ("items", Json.arr records)]).compress)
  IO.println "SURFACE_DONE"
"""


def git(repo, *args):
    return subprocess.run(
        ["git", "--no-replace-objects", "--literal-pathspecs", "-C", str(repo), *args],
        capture_output=True,
        check=True,
        timeout=60,
    ).stdout


def check_path(path):
    p = PurePosixPath(path)
    require(
        path and p.as_posix() == path and not p.is_absolute() and ".." not in p.parts,
        "invalid relative path",
    )
    return p


def committed_sources(repo, commit, scope):
    exact(scope, "repository root modules excluded")
    require(
        re.fullmatch(r"[\w.-]+/[\w.-]+", scope["repository"]),
        "invalid repository identifier",
    )
    require(
        re.fullmatch(r"[0-9a-f]{40}|[0-9a-f]{64}", commit)
        and git(repo, "cat-file", "-t", commit) == b"commit\n",
        "full Git commit required",
    )
    prefix = check_path(scope["root"])
    include = scope["modules"]
    exclude = scope["excluded"]
    require(
        type(include) is list
        and include
        and len(set(include)) == len(include)
        and type(exclude) is dict
        and not set(include).intersection(exclude),
        "ambiguous scope",
    )
    require(
        all(type(v) is str and v.strip() for v in exclude.values()),
        "exclusion needs a reason",
    )
    paths = {}
    for entry in git(
        repo, "ls-tree", "-rz", "--full-tree", commit, "--", str(prefix)
    ).split(b"\0"):
        if not entry:
            continue
        meta, path = entry.decode().split("\t", 1)
        mode, kind, blob = meta.split()
        name = str(PurePosixPath(path).relative_to(prefix))
        if name.endswith(".lean"):
            require(
                mode in {"100644", "100755"} and kind == "blob",
                "regular files required",
            )
            paths[name] = blob
    require(
        set(paths) == set(include) | set(exclude),
        "unreviewed or missing Lean files in scope",
    )
    for path in include:
        require(
            re.fullmatch(r"[\w]+(?:/[\w]+)*\.lean", path), "unsupported module path"
        )
    return {p: (paths[p], git(repo, "cat-file", "blob", paths[p])) for p in include}


def compile_inventory(sources, work):
    """Compile only the pinned sources in order. Do not load project Lake hooks."""
    modules = {}
    for filename, (_, content) in sources.items():
        dest = work / filename
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(content)
        modules[".".join(dest.relative_to(work).with_suffix("").parts)] = filename
    require(
        audit_lean_dir(work, set())["status"] == "PASS",
        "source failed the trust policy",
    )
    env = {
        k: os.environ[k]
        for k in ("PATH", "HOME", "ELAN_HOME", "TMPDIR", "LANG")
        if k in os.environ
    }
    env["LEAN_PATH"] = str(work)

    def lean(*args, data=None):
        return subprocess.run(
            ["lean", "+" + TOOLCHAIN, *args],
            cwd=work,
            env=env,
            input=data,
            capture_output=True,
            text=True,
            timeout=120,
            check=True,
        ).stdout

    for file in modules.values():
        lean("-o", str(Path(file).with_suffix(".olean")), file)
    names = lean_module_names(work, list(modules)).values()
    code = SCAN.format(
        imports="\n".join("import " + m for m in names),
        names=", ".join("`" + m for m in names),
    )
    result = lean("--stdin", data=code).splitlines()
    require(
        result and result[-1] == "SURFACE_DONE" and result.count("SURFACE_DONE") == 1,
        "incomplete Lean inventory",
    )
    records = [
        json.loads(s[len("SURFACE ") :]) for s in result if s.startswith("SURFACE ")
    ]
    require(
        [row["module"] for row in records] == list(modules),
        "missing or duplicate module",
    )
    declarations = {}
    counts = {}
    for row in records:
        filename = modules[row["module"]]
        lines = sources[filename][1].splitlines(keepends=True)
        require(
            row["total"] == len(row["items"]) + row["internal"], "inconsistent counts"
        )
        counts[filename] = {"total": row["total"], "internal": row["internal"]}
        for item in row["items"]:
            name = item["name"]
            require(name not in declarations, "duplicate public declaration")
            require(
                set(item["axioms"]) <= STANDARD_AXIOMS, "unapproved axiom dependency"
            )
            bounds = item["lines"]
            if bounds:
                start, end = bounds
                require(1 <= start <= end <= len(lines), "invalid source span")
            declarations[name] = {
                "file": filename,
                "kind": item["kind"],
                "lines": bounds,
                "type_sha256": digest(item["type"].encode()),
                "source_sha256": digest(b"".join(lines[start - 1 : end]))
                if bounds
                else None,
            }
    return declarations, counts


def inventory(repo, commit, scope):
    sources = committed_sources(repo, commit, scope)
    files = {
        name: {"blob": blob, "sha256": digest(data)}
        for name, (blob, data) in sources.items()
    }
    with tempfile.TemporaryDirectory() as tmp:
        items, counts = compile_inventory(sources, Path(tmp))
    return {
        "schema": "factory.inventory.v1",
        "repository": scope["repository"],
        "commit": commit,
        "object_format": git(repo, "rev-parse", "--show-object-format")
        .decode()
        .strip(),
        "scope_sha256": digest(encoded(scope)),
        "toolchain": TOOLCHAIN,
        "exporter_sha256": digest(
            encoded(
                {
                    name: digest(Path(__file__).with_name(name).read_bytes())
                    for name in (
                        Path(__file__).name,
                        "check_lean_axioms.py",
                        "requirement_data.py",
                    )
                }
            )
        ),
        "root": scope["root"],
        "files": files,
        "counts": counts,
        "declarations": items,
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", type=Path, required=True)
    p.add_argument("--commit", required=True)
    p.add_argument("--scope", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    opts = p.parse_args()
    try:
        payload = encoded(inventory(opts.repo, opts.commit, read_json(opts.scope)))
        write_new(opts.out, payload)
        print(digest(payload))
    except (
        OSError,
        ValueError,
        KeyError,
        TypeError,
        subprocess.SubprocessError,
    ) as exc:
        print("Inventory failed:", exc, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
