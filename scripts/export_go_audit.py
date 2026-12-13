#!/usr/bin/env python3
"""Export an audit manifest from a trusted check_go_roundtrip.py report.

Run in the protected verification job. Scope is fixed by the bridge and its
reviewed source slices, never inferred from the number of passing theorems.
"""

import argparse
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

import check_go_roundtrip
import go_examples
import go_leanrein
import go_ssot
from go_roundtrip import audit_axioms, require
from measure_audit_loc import (
    FORMAT,
    inventory,
    lines,
    load_sealed,
    measure,
    pinned,
    read,
    sha,
    tree_digest,
)

# Reviewed boundaries. Changes require a new scope review even when the replay passes.
PINS = {
    "roundtrip": (
        "adec7443565bdd49417035239938d104eccebba9f80fb9e16a1a5481ef3f19f1",
        "f884cea998cf5b1940b1745e9f49de9760cf7aa3f8941e2bbcd70e83cbff604e",
    ),
    "reservation": (
        "da3ba9c6225f626921e9c2ca87a70e8c2750c46bb27aad6cb662751a5aade34a",
        "641eb3e0e0f179287ada2d6bf0918e587b936607f02579aa9a2a5ee95c07fd55",
    ),
    "ssot": (
        "befe978c3f728d043a7bf604e0f17cb543e23e3bd3bd2c697ae3948ef7b301e7",
        "316089aeb17704a71c5b0df54836de5ba03b50098450a63951e5b3085eb89e6f",
    ),
}
TRIGGERS = "62c15fc63337c28b74b301b7817b3eefc9a94a9a39157e1ace207874f34fb3a5"
# Include callers, tests, specifications and verification code in the sample inventory.
SQL_SUITE = "tests/sqlite_adversarial_test.py"
SQL_SUITE_HASH = "c4e9b8498218778d9085c3fdf22a22d68e5c76ff98efddc70a8fef3fb99e6888"
ROOTS = [
    SQL_SUITE,
    "config/sql_schema_contract.leanrein.json",
    "assets.go",
    "cmd",
    "internal",
    "db",
    "web",
    "go.mod",
    "go.sum",
    "ci",
    "scripts",
    ".github/workflows",
    "spec/LeanRein",
    "spec/LeanRein.lean",
    "spec/lean-toolchain",
    "spec/lakefile.toml",
    "spec/lake-manifest.json",
]
GUARDS = (
    "IsValidPeerConnectorSpec",
    "CanPreparePeerDispatchEgress",
    "CanUpdatePeerDispatchEgress",
    "CanDecideApprovalRole",
    "CanAuthorizeApprovalInteractive",
    "CanAuthorizeApprovalDelegated",
)
SQL = (
    "peer_dispatch_egress_guard_ins",
    "peer_dispatch_egress_guard_upd",
    "approvals_human_role_guard_ins",
    "approvals_human_role_guard_upd",
)
IR = "spec/LeanRein/SSOTIr.lean"


def unit(rows, symbol, first, last, **evidence):
    return {
        "name": symbol,
        "first": first,
        "last": last,
        "sha256": sha(b"".join(rows[first - 1 : last])),
        **evidence,
    }


def target(path, ir, emitted, units, proof):
    return {"file": path, "ir": ir, "emitted": emitted, "units": units, "proof": proof}


def proof(stage):
    return {
        "extractor": "Go2Lean",
        "all_inputs": True,
        "lean": "passed",
        "con_ron": "--verified",
        "deferred": [],
        "axioms": stage + "/axioms.txt",
        "export": stage + "/proof.ndjson",
        "log": stage + "/con-ron.log",
    }


def example(stage, blobs):
    rows = lines(blobs[go_examples.POLICY])
    pinned(blobs[go_examples.POLICY], PINS[stage][1], "example Go scope")
    if stage == "roundtrip":
        names = ("Add", "Fits", "Remaining")
        bounds = ((1, 4), (5, 7), (8, 8))
        theorems = go_examples.SCALAR[:3]
    else:
        names = ("Accept", "Advance", "Balance")
        bounds = ((1, 2), (3, 3), (4, 4))
        theorems = go_examples.RESERVATION[:3]
    units = [
        unit(rows, n, a, b, theorem=t) for n, (a, b), t in zip(names, bounds, theorems, strict=True)
    ]
    files = ["Rules.lean", "Emit.lean", "Bridge.lean", "main.go", "lib.rs"]
    if stage == "reservation":
        files += ["Model.lean", "main.rs"]
    roots = [*files, "policy"]
    sources = {p: blobs[p] for p in [*files, go_examples.POLICY]}
    targets = [
        target(
            go_examples.POLICY,
            "Rules.lean",
            stage + "/" + go_examples.POLICY,
            units,
            proof(stage),
        ),
        target("lib.rs", "Rules.lean", stage + "/lib.rs", [], None),
    ]
    return roots, sources, targets


def span(rows, prefix, end, what):
    starts = [i for i, row in enumerate(rows) if row.startswith(prefix)]
    require(len(starts) == 1, "missing or ambiguous " + what)
    start = starts[0]
    return start + 1, rows.index(end, start) + 1


def test_triggers(src, expected_schema):
    """Execute only the reviewed, in-memory SQLite suite in the disposable archive."""
    pinned(read(src, SQL_SUITE), SQL_SUITE_HASH, "unreviewed trigger test")
    require(read(src, go_ssot.SCHEMA) == expected_schema, "wrong schema for trigger tests")
    run = subprocess.run(
        [sys.executable, "-I", "-B", SQL_SUITE],
        cwd=src,
        check=True,
        capture_output=True,
        text=True,
        timeout=90,
    )
    match = re.fullmatch(
        r"\[Gate 3\] OK: db/schema\.sql verified \(\d+ regular tables, \d+ sqlite_master tables, \d+ triggers, (\d+) adversarial & lineage assertions passed\)\.",
        run.stdout.strip(),
    )
    require(
        match and int(match[1]) >= 60 and not run.stderr,
        "missing SQLite adversarial assertions",
    )
    return {
        "path": SQL_SUITE,
        "schema_sha256": sha(expected_schema),
        "assertions": int(match[1]),
        "status": "passed",
    }


def leanrein_targets(blobs, suite):
    go = lines(blobs["machines_gen.go"])
    guards = []
    for symbol, theorem in zip(GUARDS, go_ssot.NAMES, strict=True):
        a, b = span(go, b"func " + symbol.encode() + b"(", b"}\n", symbol)
        guards.append(unit(go, symbol, a, b, theorem=theorem))
    pinned(
        b"".join(go[guards[0]["first"] - 1 : guards[-1]["last"]]),
        PINS["ssot"][1],
        "six Go guards",
    )
    sql = lines(blobs["triggers.sql"])
    triggers = []
    for i, symbol in enumerate(SQL):
        a, b = span(sql, b"CREATE TRIGGER " + symbol.encode() + b"\n", b"END;\n", symbol)
        triggers.append(
            unit(
                sql,
                symbol,
                a,
                b,
                parity=go_ssot.PEER if i < 2 else go_ssot.APPROVAL,
                adversarial=go_ssot.TESTS[2] if i < 2 else go_ssot.TESTS[4],
            )
        )
    pinned(
        b"".join(sql[triggers[0]["first"] - 1 : triggers[-1]["last"]]),
        TRIGGERS,
        "four SQL triggers",
    )
    sql_proof = {
        "suite": suite,
        "three_way_cases": 1130,
        "three_way_tests": list(go_ssot.TESTS[:2]),
        "adversarial_tests": list(go_ssot.TESTS[2:]),
        "log": "ssot/restored/store.log",
    }
    return [
        target(go_ssot.MACHINES, IR, "ssot/machines_gen.go", guards, proof("ssot")),
        target(
            "internal/policy/constants_gen.go",
            "spec/LeanRein/Constants.lean",
            "ssot/constants_gen.go",
            [],
            None,
        ),
        target(go_ssot.SCHEMA, IR, "ssot/triggers.sql", triggers, sql_proof),
    ]


def check_ssot(section, blobs):
    model = blobs["downstream/spec/LeanRein/Gen/Policy.lean"]
    require(
        model.strip()
        and model.replace(b"LeanRein.Policy", b"Live.Policy") == blobs[go_leanrein.LIVE],
        "unmatched Go2Lean model",
    )
    require(
        section["restored"] is True
        and section["tests"] == list(go_ssot.TESTS)
        and section["native_vectors"] == 1130,
        "incomplete SSOT replay",
    )
    require(
        set(section["mutations"]) == set(go_ssot.CHANGES) | {"sql_update"},
        "missing negative test",
    )
    for label, evidence in section["mutations"].items():
        test = go_ssot.PEER if label in go_ssot.BATCHES["peer"][0] else go_ssot.APPROVAL
        require(evidence["test"] == test, "wrong negative test: " + label)
        go_ssot.reject_runtime(blobs[label + "/store.log"].decode(), test, label)
        if label != "sql_update":
            theorem = "Factory." + label
            require(evidence["theorem"] == theorem, "wrong theorem: " + label)
            go_ssot.reject_proof(blobs[label + "/proof.log"].decode(), theorem)
    for phase in ("baseline", "restored"):
        coverage = {}
        for kind, (counts, digest) in go_ssot.BATCHES.items():
            pair = [f"{kind}-batch.{ext}" for ext in ("in", "out")]
            require(
                all(blobs["baseline/" + p] == blobs["restored/" + p] for p in pair),
                "trace drift",
            )
            coverage.update(
                go_ssot.check_trace(
                    *(blobs[phase + "/" + p].decode() for p in pair), counts, digest
                )
            )
        require(coverage == section["coverage"], "SSOT coverage drift")
        log = blobs[phase + "/store.log"].decode()
        require(
            "496 peer vectors agree" in log
            and "634 approval SSOT vectors agree 3-way" in log
            and "--- SKIP:" not in log
            and "--- FAIL:" not in log
            and sorted(re.findall(r"^--- PASS: (\w+) \(", log, re.MULTILINE))
            == sorted(go_ssot.TESTS),
            "missing negative boundaries or parity tests",
        )


def collect(report_path, digest, stage, repo=None):
    report = load_sealed(report_path, digest)
    require(
        type(report["schema"]) is int
        and report["schema"] == 1
        and report["status"] == "passed"
        and report["tools"]["go2lean"] == "v0.5.0"
        and "version 4.36.0," in report["tools"]["lean"]
        and report["factory"].get("dirty") is False
        and report["factory"]["sources"] == check_go_roundtrip.factory()["sources"],
        "expected a clean, successful Factory Go verification",
    )
    section = report[stage]
    files = dict(section["sha256"])
    for label, evidence in section["mutations"].items():
        for name, expected in evidence["sha256"].items():
            rel = label + "/" + name
            require(rel not in files, "duplicate evidence path")
            files[rel] = expected
    blobs = {}
    evidence = {report_path.name: digest}
    for key, expected in files.items():
        rel = stage + "/" + key
        data = read(report_path.parent, rel)
        pinned(data, expected, rel)
        blobs[key] = data
        evidence[rel] = expected
    pinned(blobs["Bridge.lean"], PINS[stage][0], "unreviewed bridge")
    names = {
        "roundtrip": go_examples.SCALAR,
        "reservation": go_examples.RESERVATION,
        "ssot": go_ssot.NAMES,
    }[stage]
    require(
        audit_axioms(blobs["axioms.txt"].decode(), names, () if stage == "ssot" else names[:3])
        == section["axioms"],
        "proof scope drift",
    )
    n = section["con_ron_verified_declarations"]
    require(
        type(n) is int
        and n > 0
        and f"con-ron: accepted {n} declarations (--verified)"
        in blobs["con-ron.log"].decode().splitlines(),
        "independent replay missing",
    )
    if stage == "ssot":
        revision = section["revision"]
        require(
            repo
            and re.fullmatch(r"[a-f0-9]{40}", revision)
            and revision == report["leanrein"]["revision"],
            "SSOT export needs --repo and matching revisions",
        )
        check_ssot(section, blobs)
        roots = ROOTS
        with tempfile.TemporaryDirectory() as td:
            # Derive the complete inventory from the verified commit, never the working tree.
            src = go_leanrein.archive(repo, revision, Path(td))
            sources = inventory(src, roots)
            suite = test_triggers(src, blobs["downstream/" + go_ssot.SCHEMA])
        for key, data in blobs.items():
            if key.startswith("LeanRein/"):
                require(sources["spec/" + key] == data, "Lean source mismatch: " + key)
            if key.startswith("downstream/") and key != "downstream/" + go_ssot.LAUNCHER:
                require(
                    sources[key.removeprefix("downstream/")] == data,
                    "source mismatch: " + key,
                )
        targets = leanrein_targets(blobs, suite)
    else:
        require(
            section["native_vectors"] == {"roundtrip": 81, "reservation": 1280}[stage]
            and set(section["mutations"]) == {m[0] for m in go_examples.CHANGES[stage]},
            "incomplete example verification",
        )
        stateful = stage == "reservation"
        oracle = go_examples.oracle(blobs["vectors.txt"].decode(), stateful)
        require(
            blobs[go_examples.MODEL].strip()
            and list(oracle.values()) == blobs["native.txt"].decode().splitlines(),
            "missing Go2Lean model or mismatched native replay",
        )
        for label, old, new, symbol in go_examples.CHANGES[stage]:
            negative = section["mutations"][label]
            code = blobs[go_examples.POLICY].decode()
            replay = blobs[label + "/native.txt"].decode().splitlines()
            diffs = [
                [k, v, out] for (k, v), out in zip(oracle.items(), replay, strict=True) if out != v
            ]
            require(
                negative["symbol"] == symbol
                and code.count(old) == 1
                and blobs[label + "/" + go_examples.POLICY].decode() == code.replace(old, new)
                and blobs[label + "/" + go_examples.MODEL] != blobs[go_examples.MODEL]
                and all(go_examples.valid_output(row, stateful) for row in replay)
                and diffs
                and len(diffs) == negative["mismatches"]
                and diffs[0] == negative["witness"]
                and ("\n  Policy." + symbol + " ") in blobs[label + "/failure.log"].decode(),
                "missing example counterexample",
            )
        roots, sources, targets = example(stage, blobs)
    return {
        "format": FORMAT,
        "report": report_path.name,
        "evidence": evidence,
        "roots": roots,
        "inventory_sha256": tree_digest(sources),
        "targets": targets,
    }, sources


def export(report, digest, stage, repo=None):
    manifest, source = collect(report, digest, stage, repo)
    destination = report.with_name(stage + ".audit.json")
    data = (json.dumps(manifest, sort_keys=True, indent=2) + "\n").encode()
    # Exercise the consumer on a separate copy before writing any trusted result.
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        for rel, raw in source.items():
            path = root / rel
            path.parent.mkdir(exist_ok=True, parents=True)
            path.write_bytes(raw)
        with tempfile.NamedTemporaryFile(dir=report.parent, suffix=".audit.tmp") as tmp:
            tmp.write(data)
            tmp.flush()
            result = measure(root, Path(tmp.name), sha(data))
    with destination.open("xb") as f:
        f.write(data)
    return {
        "manifest": destination.name,
        "sha256": sha(data),
        "totals": result["totals"],
    }


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--report", type=Path, required=True)
    p.add_argument(
        "--report-sha256",
        required=True,
        help="Digest from the protected round-trip job",
    )
    p.add_argument("--stage", choices=tuple(PINS), required=True)
    p.add_argument("--repo", type=Path, help="Trusted LeanRein Git repository for --stage ssot")
    args = p.parse_args(argv)
    try:
        print(json.dumps(export(args.report, args.report_sha256, args.stage, args.repo), indent=2))
    except (
        OSError,
        ValueError,
        KeyError,
        TypeError,
        IndexError,
        RecursionError,
        subprocess.SubprocessError,
    ) as exc:
        print(f"Audit export failed: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
