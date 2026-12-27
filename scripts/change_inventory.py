"""Compiled dependency inventory for trusted Lake projects. Never skips a gate."""

import argparse
import json
from pathlib import Path

from check_theorem_locks import _compiled_graph
from requirement_data import digest, encoded, exact, pinned_json, require, write_new


def inventory(root):
    nodes, done = {}, []
    for line in _compiled_graph(root, {}, "changeGraph"):
        if line.startswith("CHANGE_DONE "):
            done.append(json.loads(line.split(" ", 1)[1]))
        if not line.startswith("CHANGE "):
            continue
        name, module, kind, deps, typ, body, audit = json.loads(line[7:])
        require(name not in nodes, "duplicate declaration")
        nodes[name] = dict(module=module, kind=kind, deps=sorted(set(deps)),
                           expression=digest(encoded([typ, body])), audit=audit)
    require(len(done) == 1 and done[0][1] == len(nodes) > 0, "incomplete inventory")
    files = {}
    for file in sorted(root.rglob("*")):
        rel = file.relative_to(root)
        if set(rel.parts) & {".git", ".lake", "__pycache__"} or not file.is_file():
            continue
        if file.suffix == ".lean" and file.name != "lakefile.lean":
            continue
        # No edges from scripts, generators, manifests or data to declarations.
        files[rel.as_posix()] = digest(file.read_bytes())
    return {"lean": done[0][0], "nodes": nodes, "untracked_inputs": files}


def closure(edges, start):
    todo = list(start)
    seen = set()
    while todo:
        key = todo.pop()
        if key not in seen:
            seen.add(key)
            todo.extend(edges.get(key, ()))
    return seen


def isolation(graph, spec, impl):
    """Namespaces are explicit so unrelated examples keep their existing policy."""
    nodes = graph["nodes"]
    edges = {k: row["deps"] for k, row in nodes.items()}

    def select(prefix):
        require(prefix and not prefix.endswith("."), "invalid namespace")
        return {k for k, row in nodes.items() if row["audit"]["user_name"].startswith(prefix + ".")}

    specs, implementations = select(spec), select(impl)
    targets = {n for n in specs if nodes[n]["kind"] in {"definition", "opaque", "axiom"}}
    require(targets and any(nodes[n]["kind"] == "definition" for n in implementations)
            and not specs & implementations, "empty or overlapping namespaces")
    copied = {nodes[n]["expression"] for n in implementations if nodes[n]["kind"] == "definition"}
    violations = {}
    for name in sorted(targets):
        reached = closure(edges, [name])
        blocked = reached & implementations
        for dep in reached & nodes.keys():
            row = nodes[dep]
            if row["kind"] in {"axiom", "opaque"} or row["expression"] in copied:
                blocked.add(dep)
        if blocked:
            violations[name] = sorted(blocked)
    return violations


def constructive_plan(graph, plan):
    """Every public theorem in the selected namespace needs an explicit decision."""
    exact(plan, "namespace pairs allow_declarative")
    namespace, pairs, exemptions = plan["namespace"], plan["pairs"], plan["allow_declarative"]
    require(isinstance(namespace, str) and all(p.strip() for p in namespace.split(".")),
            "invalid constructive namespace")
    require(type(pairs) is dict and pairs and type(exemptions) is dict, "missing constructive pairs")
    require(all(isinstance(v, str) and v.strip() for v in [*pairs.values(), *exemptions.values()]),
            "missing definition or declarative reason")
    require(not pairs.keys() & exemptions.keys(), "paired theorem cannot be exempt")
    targets = {name for name, row in graph["nodes"].items()
               if name.startswith(namespace + ".") and row["audit"]["public_theorem"]}
    require((pairs.keys() | exemptions.keys()) <= targets, "unknown or out-of-scope theorem")
    findings = constructive(graph, [(impl, thm) for thm, impl in sorted(pairs.items())])
    for name in sorted(targets - pairs.keys() - exemptions.keys()):
        findings.append(dict(rule="NON_CONSTRUCTIVE_ESCAPE", theorem=name,
                             definition=None, reasons=["unpaired theorem"]))
    return findings


def constructive(graph, pairs):
    """Check explicit public contracts. Only executable bodies need to compute."""
    nodes = graph["nodes"]
    edges = {n: row["audit"]["body_deps"] for n, row in nodes.items()
             if row["kind"] == "definition"}
    findings = []
    for impl, proof in pairs:
        errors = set()
        if impl not in edges:
            errors.add("missing definition")
        elif nodes[impl]["audit"]["logical"]:
            errors.add("expected a data-producing definition")
        if nodes.get(proof, {}).get("kind") != "theorem":
            errors.add("missing theorem")
        else:
            goal = nodes[proof]["audit"]
            if goal["existential"] or impl not in goal["conclusion"]:
                errors.add("conclusion must refer to the definition directly")
        for name in closure(edges, [impl]) & nodes.keys():
            node = nodes[name]
            if node["kind"] in {"axiom", "opaque"} or node["audit"]["noncomputable"]:
                errors.add(name)
            if node["kind"] == "definition":
                errors.update(node["audit"]["escapes"])
        if errors:
            findings.append(dict(rule="NON_CONSTRUCTIVE_ESCAPE", definition=impl,
                                 theorem=proof, reasons=sorted(errors)))
    return findings


def impact(graph, previous=None, previous_pin=None):
    nodes = graph["nodes"]
    if previous is not None:
        require(previous["schema"] == "change_inventory.v1" and
                digest(encoded(previous)) == previous_pin, "broken previous link")
    old = previous["graph"]["nodes"] if previous else {}
    changes = {n for n in old.keys() | nodes.keys() if old.get(n) != nodes.get(n)}
    reverse = {}
    for source in (old, nodes):
        for n, row in source.items():
            for dep in row["deps"]:
                reverse.setdefault(dep, set()).add(n)
    affected = closure(reverse, changes)
    targets = {n for n, row in nodes.items() if row["kind"] == "theorem"}
    # Opaque/inductive payloads and files outside Lean are not fully captured.
    unknown = {k for k, v in nodes.items() if v["kind"] not in {"theorem", "definition"}}
    frontier = {d for v in nodes.values() for d in v["deps"] if d not in nodes}
    files = graph["untracked_inputs"]
    old_files = previous["graph"]["untracked_inputs"] if previous else {}
    file_changes = sorted(n for n in files.keys() | old_files.keys() if files.get(n) != old_files.get(n))
    if not previous or file_changes or graph["lean"] != previous["graph"]["lean"]:
        affected.update(targets)
    affected.update(closure(reverse, unknown))
    return dict(schema="change_inventory.v1", previous_sha256=previous_pin, graph=graph,
                changed=sorted(changes), recheck=sorted(targets & affected),
                outside_closure=sorted(targets - affected), full_verification_required=True,
                opaque_or_unsupported=len(unknown), imported_symbols=len(frontier),
                untracked_inputs=len(files), changed_inputs=file_changes)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("--previous", type=Path)
    parser.add_argument("--previous-sha256")
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    require(bool(args.previous) == bool(args.previous_sha256), "incomplete previous pin")
    require(not args.out.resolve().is_relative_to(args.root.resolve()),
            "keep the inventory outside its own input tree")
    prev = pinned_json(args.previous, args.previous_sha256) if args.previous else None
    report = impact(inventory(args.root), prev, args.previous_sha256)
    data = encoded(report)
    write_new(args.out, data)
    print(digest(data))


if __name__ == "__main__":
    main()
