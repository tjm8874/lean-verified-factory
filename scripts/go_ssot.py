"""Regenerate LeanRein's policies from SSOTIr and check their extracted semantics."""
from collections import Counter
import hashlib
import re
import shutil

from go_leanrein import EX, LIVE, archive, check_live_model, mutated
from go_roundtrip import (audit_axioms, compile_lean, environment, extract, hashes, prove, require,
                          run, sha)

ROOTS = ("LeanRein/SSOTIr.lean", "LeanRein/Emit.lean", "LeanRein/OracleCli.lean")
EMIT = {"machines_gen.go": "--emit-go-machines", "constants_gen.go": "--emit-go-constants",
        "triggers.sql": "--emit-sql-triggers"}
MARKER = b"-- BEGIN LEAN-GENERATED SSOT TRIGGERS"
MACHINES = "internal/policy/machines_gen.go"
SCHEMA = "db/schema.sql"
LAUNCHER = "spec/.lake/build/bin/leanrein-oracle"
STORE_SOURCES = ("internal/store/issue162_test.go", "internal/store/issue167_test.go",
                 "internal/store/approval_ssot_parity_test.go")
PEER = "TestIssue162LeanGoSQLite"
APPROVAL = "TestIssue167_LeanGoSQLiteApprovalParity"
TESTS = (PEER, APPROVAL, "TestIssue162GuardBoundaries", "TestIssue167_GuardBoundaries",
         "TestIssue167_ApprovalSSOTGuardTriggersAndRoleMatrix")
# Hash only the sorted input rows, without final LF. Decisions always come from Lean.
BATCHES = {
    "peer": ({"connector": 336, "prepare": 108, "update": 52},
             "2f9819d8492b3a3dc26d15074d2aa2a3624485fc4b58d0dc445f85717f851bf9"),
    "approval": ({"role": 90, "interactive": 384, "delegated": 160},
                 "39b54095347f47874cc477fa09f445f69f4a4789e5989999fb7c0999b234c4a0"),
}
CHANGES = {
    "connector": ('auth == "api_key"', 'auth == "omitted"'),
    "prepare": ('channel == "allowlisted"', 'channel == "omitted"'),
    "update": ('next == "failed"', 'next == "omitted"'),
    "role": ('principalKind == "human"', 'principalKind == "omitted"'),
    "interactive": ("proofLen >= MinAssuranceProofLen", "proofLen > MinAssuranceProofLen"),
    "delegated": ('allowedActions == "merge_and_release"', 'allowedActions == "omitted"'),
}
NAMES = tuple("Factory." + name for name in CHANGES)


def spec_sources(spec, lib):
    """Ask Lean for direct imports, then emit each local source once in dependency order."""
    spec = spec.resolve()
    env = dict(environment(spec, lib), LEAN_SRC_PATH=str(spec))
    ordered = {}
    visiting = set()

    def visit(name):
        if name in ordered:
            return
        require(name not in visiting, f"cyclic LeanRein import: {name}")
        require(name.startswith("LeanRein/") and name.endswith(".lean") and (spec / name).is_file(),
                f"missing or unsupported LeanRein dependency: {name}")
        visiting.add(name)
        for line in run(spec, "lean", "--src-deps", name, env=env).splitlines():
            dependency = (spec / line).resolve()
            if dependency.is_relative_to(spec):
                visit(dependency.relative_to(spec).as_posix())
        visiting.remove(name)
        ordered[name] = None

    for root in ROOTS:
        visit(root)
    return list(ordered)


def build_spec(src, d, lib):
    spec = src / "spec"
    inputs = spec_sources(spec, lib)
    for name in inputs:
        target = d / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(spec / name, target)
        compile_lean(d, lib, name.removesuffix(".lean"))
    return inputs


def sync_generated(src, d):
    # Only the delimited, generated tail of schema.sql belongs to this emitter.
    schema = (src / SCHEMA).read_bytes()
    prefix, start, tail = schema.partition(MARKER)
    sql = (d / "triggers.sql").read_bytes()
    require(start and MARKER not in tail and start + tail == sql, "generated trigger drift")
    for name in ("machines_gen.go", "constants_gen.go"):
        target = src / "internal/policy" / name
        require(target.read_bytes() == (d / name).read_bytes(), f"generated {name} drift")
        shutil.copyfile(d / name, target)
    (src / SCHEMA).write_bytes(prefix + sql)


def regenerate(d, lib):
    def emit():
        for name, option in EMIT.items():
            run(d, "lean", "--run", "LeanRein/Emit.lean", option, name, env=environment(d, lib))
        return hashes(d, EMIT)
    first = emit()
    for name in EMIT:
        (d / name).unlink()
    require(first == emit(), "nondeterministic LeanRein emitter")


def check_trace(inputs, outputs, counts, digest):
    rows, answers = inputs.splitlines(), outputs.splitlines()
    labels = [row.partition("|")[0] for row in rows]
    require(len(set(rows)) == len(rows) and Counter(labels) == counts,
            "incomplete or duplicate SSOT inputs")
    require(hashlib.sha256("\n".join(sorted(rows)).encode()).hexdigest() == digest,
            "SSOT input matrix changed")
    require(len(rows) == len(answers) and set(answers) == {"true", "false"}, "invalid SSOT answers")
    accepted = Counter(label for label, answer in zip(labels, answers, strict=True) if answer == "true")
    require(all(0 < accepted[k] < n for k, n in counts.items()), "missing SSOT decision branch")
    return {k: {"vectors": n, "accepted": accepted[k]} for k, n in counts.items()}


def store_tests(src, d, lib, trial, tests, expected=0):
    env = dict(environment(d, lib), FACTORY_SPEC=str(d), FACTORY_TRACE=str(trial))
    return run(src, "go", "test", "-mod=readonly", "./internal/store", "-run", "^(" + "|".join(tests)
               + ")$", "-count=1", "-v", env=env, expected=expected, output=trial / "store.log")


def replay(src, d, lib, trial):
    trial.mkdir()
    log = store_tests(src, d, lib, trial, TESTS)
    require(sorted(re.findall(r"^--- PASS: (\w+) \(", log, re.MULTILINE)) == sorted(TESTS)
            and "--- SKIP:" not in log and "496 peer vectors agree" in log
            and "634 approval SSOT vectors agree 3-way" in log, "missing SSOT comparisons")
    coverage = {}
    traces = []
    for kind, (counts, digest) in BATCHES.items():
        files = [kind + "-batch." + ext for ext in ("in", "out")]
        traces.extend(files)
        coverage.update(check_trace(*[(trial / name).read_text() for name in files], counts, digest))
    return coverage, hashes(trial, traces)


def reject_proof(log, target):
    # Require exactly the selected theorem to fail definitional equality.
    errors = [line for line in log.splitlines() if "error:" in line]
    failures = [line for line in log.splitlines() if "sorryAx" in line]
    require(len(errors) == 1 and re.match(r"^Bridge\.lean:\d+:\d+: error: Tactic `rfl` failed: The left-hand side$", errors[0])
            and len(failures) == 1 and failures[0].startswith(f"'{target}' depends on axioms: [")
            and "timeout" not in log.lower(), f"unexpected SSOT proof failure for {target}")
    audit_axioms(log, [name for name in NAMES if name != target], ())


def reject_runtime(log, test, label):
    if test == PEER:
        pattern = rf": {label}\|[^\n]* Go=false SQL=<nil>$"
    else:
        operation = "role UPDATE" if label == "sql_update" else label + " INSERT"
        pattern = rf": {operation} mismatch \([^\n]+\): go=false sqlErr=<nil>$"
    require(re.findall(r"^--- FAIL: (\w+) \(", log, re.MULTILINE) == [test]
            and re.search(pattern, log, re.MULTILINE) and "timeout" not in log.lower()
            and "panic:" not in log, f"unexpected SSOT runtime failure: {log[-1200:]}")


def go_negative(src, d, lib, label, old, new):
    trial = d / label
    trial.mkdir()
    test = PEER if label in BATCHES["peer"][0] else APPROVAL
    target = "Factory." + label
    path = src / MACHINES
    # Leave annotations untouched and change only the executable Go expression.
    lines = [line for line in path.read_text().splitlines() if line.startswith("\tif ") and old in line]
    require(len(lines) == 1 and lines[0].count(old) == 1, f"{label} mutation site changed")
    with mutated(path, lines[0], lines[0].replace(old, new)):
        shutil.copyfile(path, trial / "machines_gen.go")
        shutil.copyfile(d / "Bridge.lean", trial / "Bridge.lean")
        extract(trial, lib, src / "internal/policy", "Live")
        require(sha(trial / LIVE) != sha(d / LIVE), f"{label} not extracted")
        failure = run(trial, "lean", "Bridge.lean", env=environment(trial, lib, d),
                      expected=1, output=trial / "proof.log")
        reject_proof(failure, target)
        reject_runtime(store_tests(src, d, lib, trial, [test], 1), test, label)
    return {"theorem": target, "test": test,
            "sha256": hashes(trial, ["machines_gen.go", LIVE, "Bridge.lean", "proof.log", "store.log"])}


def sql_negative(src, d, lib):
    trial = d / "sql_update"
    trial.mkdir()
    header = "CREATE TRIGGER approvals_human_role_guard_upd\nBEFORE UPDATE ON approvals\nWHEN "
    condition = "NEW.status = 'approved' OR NEW.decided_by_principal IS NOT NULL"
    with mutated(src / SCHEMA, header + condition, header + "0"):
        shutil.copyfile(src / SCHEMA, trial / "schema.sql")
        reject_runtime(store_tests(src, d, lib, trial, [APPROVAL], 1), APPROVAL, "sql_update")
    return {"test": APPROVAL, "sha256": hashes(trial, ["schema.sql", "store.log"])}


def verify(repo, revision, lib, d):
    d.mkdir()
    src = archive(repo, revision, d)
    inputs = build_spec(src, d, lib)
    regenerate(d, lib)
    sync_generated(src, d)
    shutil.copyfile(EX / "ssot/Bridge.lean", d / "Bridge.lean")
    launcher = src / LAUNCHER
    launcher.parent.mkdir(parents=True, exist_ok=True)
    require(not launcher.exists(), "oracle launcher name collision")
    shutil.copyfile(EX / "ssot/leanrein-oracle.sh", launcher)
    launcher.chmod(0o700)
    sources = hashes(src, [MACHINES, SCHEMA, "internal/policy/constants_gen.go", LAUNCHER,
                           *STORE_SOURCES, "spec/LeanRein/Gen/Policy.lean", "go.mod", "go.sum"])
    check_live_model(src, d, lib)
    original = prove(d, lib, NAMES, ())
    coverage, traces = replay(src, d, lib, d / "baseline")
    negatives = {k: go_negative(src, d, lib, k, *v) for k, v in CHANGES.items()}
    negatives["sql_update"] = sql_negative(src, d, lib)
    require(hashes(src, sources) == sources, "SSOT restoration failed")
    check_live_model(src, d, lib)
    require(prove(d, lib, NAMES, ()) == original, "SSOT proof changed after restoration")
    require(replay(src, d, lib, d / "restored") == (coverage, traces), "SSOT replay changed after restoration")
    files = [*inputs, *EMIT, "Bridge.lean", LIVE, "axioms.txt", "proof.ndjson", "con-ron.log",
             *("downstream/" + name for name in sources),
             *(phase + "/" + name for phase in ("baseline", "restored") for name in (*traces, "store.log"))]
    return {**original, "revision": revision, "coverage": coverage, "tests": list(TESTS),
            "native_vectors": sum(v["vectors"] for v in coverage.values()),
            "mutations": negatives, "restored": True, "sha256": hashes(d, files)}
