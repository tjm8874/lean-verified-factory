"""Trusted Lake projects only. Keep the specification pin separate from proof evidence."""

from collections import Counter
import json
import shutil
import subprocess
import tempfile
from pathlib import Path

from check_lean_axioms import STANDARD_AXIOMS, audit_lean_dir, lean_module_names
from check_theorem_locks import _compiled_graph
from requirement_data import digest, encoded, pinned_json, require, write_new

SCHEMA = "theorem_review.v1"
METRICS = ("proof_tokens", "elab_heartbeats")
HELPER = Path(__file__).with_name("proof_cost.lean").resolve()


def run(root, *cmd):
    proc = subprocess.run(
        cmd, check=False, cwd=root, capture_output=True, text=True, timeout=300
    )
    require(proc.returncode == 0, "compiled review step failed")
    return proc.stdout.splitlines()


def measure(root):
    require(audit_lean_dir(root, set())["status"] == "PASS", "source audit")
    modules = lean_module_names(root, [])
    require(modules, "missing modules")
    run(root, "lake", "build")
    # Lake's default targets can omit libraries. Build all local inputs too.
    run(root, "lake", "build", *modules)
    rows = []
    for mod in modules:
        file = mod.replace(".", "/") + ".lean"
        lines = run(root, "lake", "env", "lean", "--run", str(HELPER), file, mod)
        require(lines.count("COST_DONE") == 1, "incomplete cost record")
        for line in lines:
            if not line.startswith("COST "):
                continue
            rows.append((file, *json.loads(line[5:])))
    # Preserve v1 lock keys when unique. For collisions use the elaborated
    # names identified by the compiler at each declaration's source position.
    counts = Counter(row[1] for row in rows)
    found = {}
    for file, label, qualified, tokens, beats, a, b in rows:
        name = qualified if counts[label] > 1 else label
        require(name not in found and tokens > 0 and beats > 0, "ambiguous theorem")
        found[name] = {
            "file": file,
            "proof_tokens": tokens,
            "elab_heartbeats": beats,
            "start": a,
            "end": b,
        }
    require(found, "no review targets")
    return found


def snapshot(root, *, nat_max=4, budget=125):
    found = measure(root)
    nodes = {name: {} for name in found}
    evidence = {}
    for line in _compiled_graph(root, found, "reviewGraph", nat_max=nat_max, budget=budget):
        if line.startswith("LOCK_ROW "):
            key, name, typ, body = json.loads(line[9:])
            require(name not in nodes[key], "duplicate closure node")
            nodes[key][name] = digest(encoded([typ, body]))
        if line.startswith("REVIEW "):
            key, name, lean, axs, used, eq, samples, joint = json.loads(line[7:])
            require(
                key not in evidence and set(axs) <= STANDARD_AXIOMS, "invalid evidence"
            )
            evidence[key] = {
                "target": name,
                "lean": lean,
                "proof_binder_used": used,
                "conclusion_defeq": eq,
                "premise_at_nat_0_to_4": samples,
                "joint_nat": joint,
            }
    require(evidence.keys() == found.keys(), "incomplete review")
    locks = {}
    for key, data in found.items():
        ev = evidence[key]
        require(ev["target"] in nodes[key], "missing declaration")
        spec = {
            "file": data["file"],
            "target": ev["target"],
            "lean": ev["lean"],
            "nodes": nodes[key],
        }
        pin = digest(encoded(spec))
        locks[key] = dict(
            spec=spec,
            fingerprint=pin,
            questions=dict(fingerprint=pin, **ev),
            **{m: data[m] for m in METRICS},
        )
    return {
        "schema_version": SCHEMA,
        "build": "pass",
        "max_cost_percent": 150,
        "locks": locks,
    }, found


def review_index(review):
    require(
        review["schema_version"] == SCHEMA and review["build"] == "pass", "bad review"
    )
    require(
        type(review["max_cost_percent"]) is int and review["max_cost_percent"] >= 100,
        "invalid cost budget",
    )
    index = {}
    for key, row in review["locks"].items():
        pin = digest(encoded(row["spec"]))
        require(
            pin == row["fingerprint"] == row["questions"]["fingerprint"],
            "broken binding",
        )
        require(
            all(type(row[m]) is int and row[m] > 0 for m in METRICS), "missing baseline"
        )
        index[key] = pin
    require(index, "empty review")
    return index


def dominance(before, after):
    delta = [after[m] - before[m] for m in METRICS]
    if not any(delta):
        return "unchanged"
    if max(delta) <= 0:
        return "improved"
    if min(delta) >= 0:
        return "regressed"
    return "tradeoff"


def compare(baseline, current):
    old, new = review_index(baseline), review_index(current)
    stale = sorted(k for k in old.keys() | new.keys() if old.get(k) != new.get(k))
    over = {}
    for k in sorted(old.keys() & new.keys()):
        for m in METRICS:
            cap = baseline["locks"][k][m] * baseline["max_cost_percent"] // 100
            if current["locks"][k][m] > cap:
                over.setdefault(k, {})[m] = cap
    return {
        "status": "FAIL" if stale or over else "PASS",
        "stale": stale,
        "exceeded_limits": over,
        "pareto": {k: dominance(baseline["locks"][k], current["locks"][k])
                   for k in sorted(old.keys() & new.keys()) if old[k] == new[k]},
        "observed": current,
    }


def compress(root, baseline, current, found, key, **limits):
    """Try exactly one local simplification. Never edit the submission."""
    require(key in found, "unknown proof")
    loc = found[key]
    source = (root / loc["file"]).read_bytes()
    a, b = loc["start"], loc["end"]
    require(source[a:b].startswith(b":="), "unsupported proof")
    with tempfile.TemporaryDirectory() as tmp:
        clone = Path(tmp) / "spec"
        shutil.copytree(root, clone, ignore=shutil.ignore_patterns(".lake", ".git"))
        (clone / loc["file"]).write_bytes(source[:a] + b":= by rfl" + source[b:])
        candidate, _ = snapshot(clone, **limits)
    result = compare(baseline, candidate)
    before, after = current["locks"][key], candidate["locks"][key]
    require(
        result["status"] == "PASS"
        and after[METRICS[0]] < before[METRICS[0]]
        and after[METRICS[1]] <= before[METRICS[1]],
        "no verified reduction",
    )
    return {
        "theorem": key,
        "replacement": ":= by rfl",
        "original_sha256": digest(source),
        "verified": after,
    }


def review_cli(args):
    try:
        root = Path(args.spec_dir).resolve()
        path = Path(args.locks)
        limits = dict(nat_max=args.review_nat_max, budget=args.review_budget)
        if args.generate:
            data = encoded(snapshot(root, **limits)[0])
            write_new(path, data)
            result = {"status": "PASS", "sha256": digest(data)}
        else:
            baseline = pinned_json(path, args.review_sha256)
            review_index(baseline)
            current, found = snapshot(root, **limits)
            result = compare(baseline, current)
            if args.compress:
                require(not result["stale"], "cannot compress changed statements")
                result["proposal"] = compress(
                    root, baseline, current, found, args.compress, **limits
                )
    except (
        ValueError,
        KeyError,
        AttributeError,
        TypeError,
        OSError,
        subprocess.SubprocessError,
        RecursionError,
    ):
        result = {
            "status": "FAIL",
            "error": "invalid review, build, or compression attempt",
        }
    print(encoded(result).decode(), end="")
    return int(result["status"] != "PASS")
