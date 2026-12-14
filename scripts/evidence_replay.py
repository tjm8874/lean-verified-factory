"""Offline research replay. These records are observations, never authority to change a rule."""

import re
from datetime import datetime

from requirement_data import decode, digest, encoded, exact, require

KINDS = ("evidence", "proposals", "decisions")
ID = re.compile(r"[a-zA-Z][A-Za-z0-9_-]{0,95}")
SHA1 = re.compile(r"[a-f0-9]{40}")
DECL = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)+")
SOURCES = {
    "research",
    "specification",
    "code",
    "log",
    "data",
    "minutes",
    "observation",
    "policy",
}
MAX_INPUT = 8_000_000


def match(pattern, value):
    require(isinstance(value, str) and pattern.fullmatch(value), "invalid identifier")


def prose(value):
    require(isinstance(value, str) and value.strip(), "missing text")


def evidence(row, incoming):
    exact(
        row,
        "id kind reference version section retrieved_at visibility sha256 action supersedes"
        + (" content" if incoming else ""),
    )
    for name in ("reference", "version", "section"):
        prose(row[name])
        require(row[name] == row[name].strip(), "ambiguous source locator")
    require(row["kind"] in SOURCES, "invalid source kind")
    require(
        row["visibility"] in ("public", "synthetic", "private"), "invalid visibility"
    )
    require(row["action"] in ("record", "correct", "withdraw"), "invalid action")
    if row["action"] == "record":
        require(row["supersedes"] is None, "unexpected predecessor")
    else:
        match(ID, row["supersedes"])
    timestamp = row["retrieved_at"]
    match(
        re.compile(r"[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z"), timestamp
    )
    datetime.strptime(timestamp, "%Y-%m-%dT%H:%M:%SZ")
    match(re.compile("[0-9a-f]{64}"), row["sha256"])
    if incoming:
        # Keep a digest, not the material itself. Never interpret commands or fetch URLs.
        content = row.pop("content")
        prose(content)
        require(digest(content.encode()) == row["sha256"], "source hash mismatch")


def proposal(row):
    exact(
        row,
        "id rule base evidence hypothesis preconditions falsifier expected unresolved",
    )
    match(ID, row["rule"])
    match(SHA1, row["base"])
    for name in ("hypothesis", "preconditions", "falsifier", "expected"):
        prose(row[name])
    deps = row["evidence"]
    require(type(deps) is list and deps, "proposal needs evidence")
    for key in deps:
        match(ID, key)
    require(len(set(deps)) == len(deps), "repeated dependency")
    deps.sort()
    require(type(row["unresolved"]) is list, "invalid open questions")
    for question in row["unresolved"]:
        prose(question)


def decision(row):
    exact(row, "id proposal outcome declaration version reason simulated")
    require(row["simulated"] is True, "only simulated decisions may be replayed")
    require(row["outcome"] in ("accepted", "rejected", "held"), "invalid decision")
    match(ID, row["proposal"])
    match(DECL, row["declaration"])
    match(SHA1, row["version"])
    prose(row["reason"])


def validate(kind, row, *, incoming):
    if kind == "evidence":
        evidence(row, incoming)
    elif kind == "proposals":
        proposal(row)
    else:
        require(kind == "decisions", "invalid record type")
        decision(row)
    match(ID, row["id"])
    encoded(row)  # Check UTF-8 and finite JSON numbers even for stored records.
    return row


def read_bundle(folder, corrections=None):
    """Read all three streams. Missing material is different from an empty stream."""
    rows = []
    pins = {}
    streams = [(k, folder / (k + ".jsonl")) for k in KINDS]
    if corrections is not None:
        streams.append(("evidence", corrections))
    for index, (kind, path) in enumerate(streams):
        require(path.is_file() and not path.is_symlink(), "missing input")
        with path.open("rb") as stream:
            raw = stream.read(MAX_INPUT + 1)
        require(len(raw) <= MAX_INPUT, "stream too large")
        pins[kind if index < 3 else "corrections"] = digest(raw)
        for line in raw.splitlines():
            row = validate(kind, decode(line), incoming=True)
            if index >= 3:
                require(
                    row["action"] != "record", "expected a correction or withdrawal"
                )
            rows.append((kind, row))
    require(rows, "no records")
    return rows, digest(encoded(pins))


def locator(row):
    return row["reference"], row["section"]


def graph(tables):
    """Validate the entire snapshot, including late arrivals. File order is immaterial."""
    sources, proposals, decisions = (tables[k] for k in KINDS)
    versions, roots, following = set(), set(), {}
    for key, row in sources.items():
        origin = locator(row)
        version = origin + (row["version"],)
        require(version not in versions, "duplicate or conflicting source version")
        versions.add(version)
        prev = row["supersedes"]
        if prev is None:
            require(origin not in roots, "revision lacks predecessor")
            roots.add(origin)
            continue
        require(
            prev in sources and prev not in following, "missing or forked predecessor"
        )
        old = sources[prev]
        require(locator(old) == origin and row["kind"] == old["kind"], "wrong lineage")
        following[prev] = key

    # Each path has outdegree <= 1. Walk backwards from its terminal revision once.
    latest = {}
    for tip in sources.keys() - following.keys():
        key = tip
        while key is not None:
            latest[key] = tip
            key = sources[key]["supersedes"]
    require(len(latest) == len(sources), "cyclic evidence")
    seen = set()
    for row in proposals.values():
        deps = row["evidence"]
        require(set(deps) <= sources.keys(), "dangling evidence")
        require(
            len({latest[key] for key in deps}) == len(deps), "mixed source revisions"
        )
        canonical = encoded({k: v for k, v in row.items() if k != "id"})
        require(canonical not in seen, "proposal ID changed")
        seen.add(canonical)
    for row in decisions.values():
        require(row["proposal"] in proposals, "dangling proposal")
    return latest


def review(tables):
    latest = graph(tables)
    sources, proposals, decisions = (tables[k] for k in KINDS)
    changed = {}
    for key, row in sorted(proposals.items()):
        reasons = []
        for original in row["evidence"]:
            tip = latest[original]
            if original != tip or sources[tip]["action"] == "withdraw":
                reasons.append(
                    {"from": original, "to": tip, "action": sources[tip]["action"]}
                )
        if reasons:
            changed[key] = reasons
    affected = sorted(k for k, v in decisions.items() if v["proposal"] in changed)
    return changed, affected


def replay(stored, incoming, pin):
    """Compute the append set and the report before writing a single record."""
    tables = {k: {} for k in KINDS}
    for kind, row in stored:
        validate(kind, row, incoming=False)
        require(row["id"] not in tables[kind], "duplicate stored ID")
        tables[kind][row["id"]] = row
    _, previous = review(tables)
    new, duplicates = [], {k: [] for k in KINDS}
    for kind, row in incoming:
        table = tables[kind]
        key = row["id"]
        if key in table:
            previous_row = table[key].copy()
            if kind == "evidence":
                previous_row["retrieved_at"] = row["retrieved_at"]
            require(row == previous_row, "immutable ID conflict")
            duplicates[kind].append(key)
        else:
            table[key] = row
            new.append((kind, row))
    changes, affected = review(tables)
    added = {k: sorted(r["id"] for t, r in new if t == k) for k in KINDS}
    counts = {
        "total": {k: len(tables[k]) for k in KINDS},
        "added": {k: len(added[k]) for k in KINDS},
        "duplicates": {k: len(duplicates[k]) for k in KINDS},
        "distinct_references": len(
            {r["reference"] for r in tables["evidence"].values()}
        ),
        "corrections": sum(r["action"] == "correct" for t, r in new if t == "evidence"),
        "withdrawals": sum(
            r["action"] == "withdraw" for t, r in new if t == "evidence"
        ),
        "affected_proposals": len(changes),
        "affected_decisions": len(affected),
        "newly_affected_decisions": len(set(affected) - set(previous)),
        "applied": 0,
    }
    return new, {
        "schema": 1,
        "mode": "replay-only",
        "bundle_sha256": pin,
        "counts": counts,
        "added": added,
        "duplicates": {k: sorted(duplicates[k]) for k in KINDS},
        "records": tables,
        "next": {
            key: "recheck_evidence"
            if key in changes
            else ("resolve_questions" if row["unresolved"] else "test_hypothesis")
            for key, row in tables["proposals"].items()
        },
        "changes": changes,
        "reconsider": affected,
        "newly_affected": sorted(set(affected) - set(previous)),
    }
