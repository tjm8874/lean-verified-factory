"""Recompute the first decision inventory from immutable Git blobs (Python 3.11+)."""
import argparse
import hashlib
import json
import subprocess
import tomllib
from pathlib import Path

HERE = Path(__file__).resolve().parents[1] / "examples/generation-rate"
PINS = {
    "LeanRein": ("0d91fd0a5c80c145b18d9d4a8411fbf911db35c6", "internal/policy/machines_gen.go"),
    "LeanSonic": ("807f984c4fbb4b040f1f92c5dc48fce35fa28c31", "crates/leansonic-core/src/generated_config_schema.rs"),
    "Factory": ("eb8b9a5c647d64561747160e05768898cb108017", "templates/guards.toml"),
}
BASE = "ci/lean_coverage_baseline.json"


def git_blob(root, sha, path):
    return subprocess.check_output(["git", "show", f"{sha}:{path}"], cwd=root)


def row(name, read):
    sha, artifact = PINS[name]
    evidence = {}

    def load(path):
        data = read(path)
        evidence[path] = hashlib.sha256(data).hexdigest()
        return data

    data = load(artifact)
    result = dict(repo=name, commit=sha, sha256=evidence)
    if name == "Factory":
        # Pin the first population. No lexical inference of proof from comments.
        guards = tomllib.loads(data.decode())["guard"]
        ids = sorted(g["id"] for g in guards)
        if not ids or len(set(ids)) != len(ids):
            raise ValueError("ambiguous catalog")
        lines = {}
        for g in guards:
            code = load(g["file"]).decode()
            if code.count(g["target"]) != 1 or "closure_sha256" in g:
                raise ValueError("review changed guard population")
            lines[g["file"]] = len(code.splitlines())
        result.update(unit="registered guard", ids=ids, covered=0, total=len(ids),
                      loc_reference_pct=0, loc_total=sum(lines.values()))
    else:
        baseline = json.loads(load(BASE))
        if baseline["status"] != "PASS" or baseline["repo_name"] != name:
            raise ValueError("invalid baseline")
        scope = baseline["critical_domain"]
        d, f = scope["decisions"], scope["functions"]
        if d["total"] != d["lean_guarded"] + d["theorem_anchored"] + d["unverified"]:
            raise ValueError("incomplete decision inventory")
        result.update(unit="critical branch or loop", covered=d["lean_guarded"], total=d["total"],
                      loc_reference_pct=f["ssot_wired_loc_pct"], loc_total=f["loc_total"],
                      branches=d["branches"]["lean_guarded"], loops=d["loops"]["lean_guarded"])
    result["pct"] = round(result["covered"] * 100 / result["total"], 2)
    return result


def verify(data, expected):
    if data != expected:
        raise ValueError("inventory or artifact drift: review the pinned snapshot")


def render(rows):
    lines = ["# Decision inventory", "",
             "| Scope | Decision unit | Covered | Rate | Reference LOC | Wired LOC |",
             "|---|---|---:|---:|---:|---:|"]
    for r in rows:
        lines.append("| {repo} | {unit} | {covered}/{total} | {pct:.2f}% | {loc_total} | {loc_reference_pct:.2f}% |".format(**r))
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in PINS:
        parser.add_argument("--" + name.lower(), required=True, type=Path)
    parser.add_argument("--out", type=Path, help="export to a new directory instead of verifying")
    parser.add_argument("--check-worktree", action="store_true")
    args = parser.parse_args()
    rows = []
    for name, (sha, _) in PINS.items():
        root = getattr(args, name.lower())
        record = row(name, lambda p: git_blob(root, sha, p))
        if args.check_worktree:
            verify(row(name, lambda p: (root / p).read_bytes()), record)
        rows.append(record)
    if args.out:
        args.out.mkdir()
    for filename, contents in [("inventory.json", json.dumps(rows, indent=2, sort_keys=True) + "\n"),
                               ("summary.md", render(rows))]:
        if args.out:
            (args.out / filename).write_text(contents)
        else:
            verify(contents, (HERE / filename).read_text())
    print(render(rows))
