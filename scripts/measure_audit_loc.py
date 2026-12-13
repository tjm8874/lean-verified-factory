#!/usr/bin/env python3
"""Count physical lines under a protected, content-bound round-trip manifest.

Only the verification job defines the inventory and units. Never execute a
command supplied by a manifest. The independent digest is a trust input.
"""

import argparse
import hashlib
import json
import os
import re
import sys
from pathlib import Path

from go_roundtrip import FOUNDATIONS, audit_axioms, require

FORMAT = "factory.audit-loc.v1"
HEX = re.compile(r"[0-9a-f]{64}")
HEADER = re.compile(
    rb"^(?:\xef\xbb\xbf)?\s*(?://|/\*)\s*(?:Code generated|@?generated|auto[- ]generated|"
    rb"(?:(?:BEGIN|END)\s+)?LEAN-GENERATED\s+SSOT)\b",
    re.IGNORECASE,
)
MARKER = re.compile(rb"^(?:\xef\xbb\xbf)?\s*--\s*(?:BEGIN|END)\s+LEAN-GENERATED\b", re.IGNORECASE)
BOUNDARY = re.compile(
    rb"-- (BEGIN|END) LEAN-GENERATED SSOT(?: ([A-Za-z0-9_-]+))?(?: \([^\r\n]*\))?"
)
CORE = {"spec", "ci", ".github", "scripts", "tools", "tests", "benches"}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def unique(pairs):
    d = dict(pairs)
    require(len(pairs) == len(d), "duplicate JSON key")
    return d


def fields(obj, names):
    require(
        type(obj) is dict and set(obj) == set(names.split()),
        "expected fields: " + names,
    )


def name(s):
    require(isinstance(s, str) and s and s.isprintable() and s.strip() == s, "invalid name")
    return s


def pinned(data, expected, what):
    require(
        isinstance(expected, str) and HEX.fullmatch(expected) and sha(data) == expected,
        f"digest mismatch: {what}",
    )


def load_sealed(path, expected):
    require(not path.is_symlink() and path.is_file(), "missing or linked manifest")
    raw = path.read_bytes()
    pinned(raw, expected, path.name)
    return json.loads(raw.decode(), object_pairs_hook=unique)


def resolve(root, rel):
    """Do not permit aliases, intermediate symlinks or traversal in either tree."""
    p = Path(name(rel))
    require(
        p.parts
        and not p.is_absolute()
        and p.as_posix() == rel
        and ".." not in p.parts
        and ".git" not in p.parts
        and "\\" not in rel
        and ":" not in rel,
        f"invalid relative path: {rel}",
    )
    current = root
    for part in p.parts:
        current = current / part
        require(not current.is_symlink(), f"symlink: {rel}")
    return current


def read(root, rel):
    p = resolve(root, rel)
    require(p.is_file(), "missing file: " + rel)
    return p.read_bytes()


def lines(data):
    # CRLF consumes one physical line. Never normalize bytes before hashing.
    require(
        b"\x00" not in data and b"\r" not in data.replace(b"\r\n", b""),
        "invalid text source",
    )
    data.decode("utf-8")
    return data.splitlines(keepends=True)


def inventory(root, roots):
    """Every regular file below an approved root is counted, including new files."""
    require(isinstance(roots, list) and roots, "empty audit scope")
    result = {}

    def visit(p):
        rel = p.relative_to(root).as_posix()
        require(not p.is_symlink() and p.name != ".git", "linked or internal path: " + rel)
        if p.is_dir():
            for child in sorted(p.iterdir()):
                visit(child)
        else:
            require(rel not in result, "duplicate scope: " + rel)
            result[rel] = read(root, rel)

    for rel in roots:
        visit(resolve(root, rel))
    require(result, "no sources in audit scope")
    return result


def tree_digest(files):
    index = {k: sha(v) for k, v in files.items()}
    return sha(json.dumps(index, sort_keys=True, separators=(",", ":")).encode())


def exported_theorems(raw):
    """Read declaration names from a pinned lean4export stream, not arbitrary substrings."""
    names = {0: ""}
    decls = set()
    for row in raw.splitlines():
        entry = json.loads(row, object_pairs_hook=unique)
        require(type(entry) is dict, "invalid kernel export")
        if "in" in entry:
            key = entry["in"]
            require(type(key) is int and key not in names, "duplicate exported name")
            part = entry.get("str", entry.get("num"))
            parent = names[part["pre"]]
            label = part["str"] if "str" in part else str(part["i"])
            names[key] = parent + "." + label if parent else label
        if "thm" in entry:
            theorem = entry["thm"]
            require(
                all(type(theorem[k]) is int and theorem[k] >= 0 for k in ("name", "type", "value")),
                "invalid theorem entry",
            )
            decls.add(names[theorem["name"]])
    return decls


def rust_scope(proof, units, blobs, path, files):
    receipts = proof["receipts"]
    require(
        type(receipts) is dict and set(receipts) == {u["name"] for u in units},
        "missing Anneal receipt",
    )
    for unit in units:
        r = json.loads(blobs[receipts[unit["name"]]].decode(), object_pairs_hook=unique)
        audit = r["audit"]
        symbol = unit["name"]
        crate = name(r["configuration"]["crate_name"])
        sources = r["sources"]
        require(
            len({s["relative_path"] for s in sources}) == len(sources)
            and path in {s["relative_path"] for s in sources}
            and all(s["sha256"] == sha(files[s["relative_path"]]) for s in sources),
            "mismatched Anneal sources",
        )
        require(
            r["schema_version"] == 3
            and r["status"] == "selected_unit_verified"
            and r["scope"]["kind"] == "selected_unit"
            and r["scope"]["roots"] == [unit["name"]]
            and not r["scope"].get("instantiations")
            and len(r["selected"]) == 1
            and r["selected"][0]["path"] in (symbol, crate + "::" + symbol)
            and r["taint_reasons"] == []
            and r.get("spec_warnings", []) == []
            and r.get("sorry_declarations", []) == []
            and r["deferred"] == []
            and r["assumptions"] == []
            and audit["theorem"] == unit["theorem"]
            and audit["exactType"] is True
            and audit["replay"] is True
            and isinstance(audit["kernelsPassed"], list)
            and "con-ron" in audit["kernelsPassed"]
            and type(audit["replayedDeclarations"]) is int
            and audit["replayedDeclarations"] > 0
            and audit["sorryDeclarations"] == []
            and isinstance(audit["axioms"], list)
            and set(audit["axioms"]) <= FOUNDATIONS,
            "incomplete or mismatched Anneal scope: " + unit["name"],
        )


def kernel(proof, blobs, ext, theorems):
    fields(
        proof,
        "extractor all_inputs lean con_ron deferred axioms export log"
        + (" receipts" if ext == ".rs" else ""),
    )
    require(
        proof["extractor"] == {".go": "Go2Lean", ".rs": "Anneal"}[ext]
        and proof["all_inputs"] is True
        and proof["lean"] == "passed"
        and proof["con_ron"] == "--verified"
        and proof["deferred"] == [],
        "incomplete all-input round-trip proof",
    )
    axioms = blobs[proof["axioms"]].decode()
    require("error:" not in axioms and "sorryAx" not in axioms, "invalid Lean proof log")
    audit_axioms(axioms, theorems, ())
    decls = exported_theorems(blobs[proof["export"]])
    require(set(theorems) <= decls, "named theorem missing from kernel export")
    log = blobs[proof["log"]].decode()
    matches = re.findall(
        r"^con-ron: accepted ([1-9][0-9]*) declarations \(--verified\)$",
        log,
        re.MULTILINE,
    )
    require(
        len(matches) == 1
        and int(matches[0]) >= len(theorems)
        and not re.search(
            r"\b(error|fail(?:ed|ure)?|panic|rejected|sorryAx)\b", log, re.IGNORECASE
        ),
        "missing con-ron --verified acceptance",
    )


def sql_tests(proof, blobs, files, path):
    fields(proof, "three_way_cases three_way_tests adversarial_tests log suite")
    suite = proof["suite"]
    fields(suite, "path status schema_sha256 assertions")
    require(
        suite["status"] == "passed"
        and type(suite["assertions"]) is int
        and suite["assertions"] > 0
        and suite["path"] in files
        and files[suite["path"]].strip()
        and suite["schema_sha256"] == sha(files[path]),
        "missing or stale adversarial SQL suite",
    )
    count = proof["three_way_cases"]
    require(type(count) is int and count > 0, "empty three-way replay")
    groups = [proof["three_way_tests"], proof["adversarial_tests"]]
    require(all(isinstance(g, list) and g for g in groups), "missing SQL tests")
    tests = [name(t) for group in groups for t in group]
    require(len(set(tests)) == len(tests), "duplicate SQL test")
    log = blobs[proof["log"]].decode()
    passed = re.findall(r"^--- PASS: (\S+) \(", log, re.MULTILINE)
    require(
        not re.search(r"^\s*(?:--- (?:SKIP|FAIL):|FAIL\b|panic:)", log, re.MULTILINE)
        and all(passed.count(t) == 1 for t in tests),
        "missing or failed SQL parity or adversarial test",
    )


def region(rows, generated):
    """The exact SQL envelope comes from the independent emitter, including both markers."""
    require(len(generated) >= 3 and b"".join(generated[1:-1]).strip(), "empty SQL region")
    start, end = (
        BOUNDARY.fullmatch(line.rstrip(b"\r\n")) for line in (generated[0], generated[-1])
    )
    require(
        start and end and start[1] == b"BEGIN" and end[1] == b"END" and start[2] == end[2],
        "invalid SQL boundaries",
    )
    require(not any(MARKER.match(r) for r in generated[1:-1]), "nested SQL markers")
    require(
        rows.count(generated[0]) == rows.count(generated[-1]) == 1,
        "ambiguous or missing SQL markers",
    )
    lo = rows.index(generated[0])
    hi = rows.index(generated[-1]) + 1
    require(hi - lo == len(generated), "inverted or changed SQL region")
    return lo, hi


def credit(root, base, files, blobs, item, covered, markers, emissions):
    fields(item, "file ir emitted units proof")
    path = name(item["file"])
    ext = Path(path).suffix
    require(
        path in files and ext in (".go", ".rs", ".sql"),
        "target outside inventory or unsupported: " + path,
    )
    require(
        not CORE.intersection(Path(path.lower()).parts) and not path.lower().endswith("_test.go"),
        "protected target: " + path,
    )
    ir = name(item["ir"])
    require(
        ir.endswith(".lean") and ir in files and files[ir].strip(),
        "missing Lean IR: " + ir,
    )
    emitted = name(item["emitted"])
    require(
        emitted in blobs and emitted not in emissions,
        "missing or reused emission: " + emitted,
    )
    emissions.add(emitted)
    require(
        not os.path.samefile(root / path, base / emitted),
        "cannot compare source to itself: " + path,
    )
    rows = lines(files[path])
    generated = lines(blobs[emitted])
    require(generated and blobs[emitted].strip(), "empty emission: " + emitted)
    if ext == ".sql":
        lo, hi = region(rows, generated)
        markers[path].update([lo, hi - 1])
    else:
        lo, hi = 0, len(rows)
        markers[path].update(i for i, r in enumerate(rows[:15]) if HEADER.match(r))
    require(rows[lo:hi] == generated, "regeneration drift: " + path)
    require(
        all(hi <= a or b <= lo for a, b in covered[path]),
        "overlapping emissions: " + path,
    )
    covered[path].append((lo, hi))

    units = item["units"]
    require(type(units) is list, "expected unit list")
    if not units:
        require(item["proof"] is None, "empty verification claim")
        return []
    proof = item["proof"]
    selected = []
    used = set()
    seen = set()
    theorems = []
    for unit in units:
        fields(
            unit,
            "name first last sha256 " + ("parity adversarial" if ext == ".sql" else "theorem"),
        )
        symbol = name(unit["name"])
        require(symbol not in seen, "duplicate scope: " + symbol)
        seen.add(symbol)
        a, b = unit["first"], unit["last"]
        require(
            type(a) is int and type(b) is int and 1 <= a <= b <= len(generated),
            "invalid range: " + symbol,
        )
        if ext == ".sql":
            require(1 < a and b < len(generated), "SQL markers cannot be credited")
        interval = range(a - 1, b)
        require(used.isdisjoint(interval), "overlapping scopes: " + symbol)
        used.update(interval)
        data = b"".join(generated[a - 1 : b])
        require(data.strip(), "empty scope: " + symbol)
        pinned(data, unit["sha256"], symbol)
        if ext != ".sql":
            theorems.append(name(unit["theorem"]))
        selected.append({**unit, "first": lo + a, "last": lo + b, "loc": b - a + 1, "ir": ir})
    if ext == ".sql":
        sql_tests(proof, blobs, files, path)
        for unit in units:
            require(
                unit["parity"] in proof["three_way_tests"]
                and unit["adversarial"] in proof["adversarial_tests"],
                "missing SQL evidence: " + unit["name"],
            )
    else:
        require(len(set(theorems)) == len(theorems), "reused theorem")
        kernel(proof, blobs, ext, theorems)
        if ext == ".rs":
            rust_scope(proof, units, blobs, path, files)
    return selected


def measure(root, manifest, trusted_sha256, max_human=None, max_file=None):
    """Return no credits until all checks, including the inventory check, have succeeded."""
    require(
        all(n is None or (type(n) is int and n >= 0) for n in (max_human, max_file)),
        "LOC limits must be nonnegative integers",
    )
    seal = load_sealed(manifest, trusted_sha256)
    fields(seal, "format roots inventory_sha256 evidence report targets")
    require(seal["format"] == FORMAT, "unsupported LOC manifest")
    files = inventory(root, seal["roots"])
    base = manifest.parent
    blobs = {}
    require(type(seal["evidence"]) is dict, "expected an evidence map")
    for path, digest in seal["evidence"].items():
        raw = read(base, path)
        pinned(raw, digest, path)
        blobs[path] = raw
    report = json.loads(blobs[seal["report"]].decode(), object_pairs_hook=unique)
    require(
        type(report) is dict and report.get("status") == "passed",
        "verification report did not pass",
    )
    covered = {p: [] for p in files}
    markers = {p: set() for p in files}
    units = {p: [] for p in files}
    emissions = set()
    require(type(seal["targets"]) is list and seal["targets"], "no registered emissions")
    for item in seal["targets"]:
        eligible = credit(root, base, files, blobs, item, covered, markers, emissions)
        if eligible and item["file"].endswith(".rs"):
            require(report.get("rust_mir") != "not_run", "Rust replay not run")
        units[item["file"]].extend(eligible)
    result = {}
    failures = []
    for path, data in sorted(files.items()):
        rows = lines(data)
        ext = Path(path).suffix.lower()
        if ext in (".go", ".rs", ".sql"):
            pattern = MARKER if ext == ".sql" else HEADER
            found = {i for i, r in enumerate(rows) if pattern.match(r)}
            require(found == markers[path], "unregistered generated marker: " + path)
        exempt = sum(x["loc"] for x in units[path])
        generated = sum(hi - lo for lo, hi in covered[path])
        human = len(rows) - exempt
        result[path] = {
            "total_loc": len(rows),
            "human_audit_loc": human,
            "proved_generated_loc": exempt if ext != ".sql" else 0,
            "tested_sql_loc": exempt if ext == ".sql" else 0,
            "generated_in_human_loc": generated - exempt,
            "units": units[path],
        }
        if max_file is not None and human > max_file:
            failures.append(f"{path}: {human} human LOC > {max_file}")
    require(
        tree_digest(files) == seal["inventory_sha256"],
        "inventory changed: sources, IR, or verification inputs",
    )
    keys = (
        "total_loc",
        "human_audit_loc",
        "proved_generated_loc",
        "tested_sql_loc",
        "generated_in_human_loc",
    )
    totals = {k: sum(row[k] for row in result.values()) for k in keys}
    if max_human is not None and totals["human_audit_loc"] > max_human:
        failures.append(f"total: {totals['human_audit_loc']} human LOC > {max_human}")
    return {
        "status": "FAIL" if failures else "PASS",
        "manifest_sha256": trusted_sha256,
        "roots": seal["roots"],
        "files": result,
        "totals": totals,
        "findings": failures,
    }


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo-root", type=Path, default=Path("."))
    ap.add_argument("--manifest", required=True, type=Path)
    ap.add_argument(
        "--trusted-sha256",
        required=True,
        help="Pin delivered separately by the protected verification job",
    )
    ap.add_argument("--max-human-loc", type=int)
    ap.add_argument("--max-file-loc", type=int)
    ap.add_argument("--json", action="store_true")
    a = ap.parse_args(argv)
    try:
        result = measure(
            a.repo_root.resolve(),
            a.manifest,
            a.trusted_sha256,
            a.max_human_loc,
            a.max_file_loc,
        )
    except (
        ValueError,
        KeyError,
        TypeError,
        IndexError,
        OSError,
        RecursionError,
    ) as exc:
        result = {"status": "FAIL", "findings": [str(exc)]}
    if a.json:
        print(json.dumps(result, indent=2, ensure_ascii=False))
    else:
        print("Audit LOC:", result["status"])
        if "totals" in result:
            print("Scope:", ", ".join(result["roots"]))
            for k, v in result["totals"].items():
                print(f"  {k}: {v}")
        for problem in result["findings"]:
            print("  " + problem, file=sys.stderr)
    return int(result["status"] != "PASS")


if __name__ == "__main__":
    sys.exit(main())
