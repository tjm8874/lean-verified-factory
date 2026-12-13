#!/usr/bin/env python3
"""Check a private, signed interview against independently exported Lean declarations.

This trusted process reads data only. It never runs candidate Lean, project hooks or Git.
The public report contains counts, opaque unit IDs and the candidate commit only.
"""

import argparse
import json
import re
import sqlite3
import subprocess
import sys
from datetime import UTC, datetime
from pathlib import Path

import requirement_ledger as ledger
from requirement_data import (
    digest,
    encoded,
    exact,
    pinned_json,
    read_json,
    require,
    write_new,
)

sys.path.insert(
    0, str(Path(__file__).resolve().parents[1] / "skills/grill-human/scripts")
)
from interview import encode, review
from roundtrip import SCOPE, compile_lean


def inventory_check(inv):
    exact(
        inv,
        "schema repository root commit object_format scope_sha256 toolchain exporter_sha256 files counts declarations",
    )
    require(
        inv["schema"] == "factory.inventory.v1"
        and inv["object_format"] in ("sha1", "sha256")
        and re.fullmatch(r"[\w.-]+/[\w.-]+", inv["repository"])
        and type(inv["declarations"]) is dict
        and type(inv["files"]) is dict
        and type(inv["counts"]) is dict,
        "invalid inventory",
    )
    length = 40 if inv["object_format"] == "sha1" else 64

    def check_hash(s, n=64):
        require(re.fullmatch("[0-9a-f]{" + str(n) + "}", s), "invalid digest")

    check_hash(inv["commit"], length)
    check_hash(inv["scope_sha256"])
    check_hash(inv["exporter_sha256"])
    require(inv["files"] and set(inv["files"]) == set(inv["counts"]), "missing files")
    seen = {name: 0 for name in inv["files"]}
    for item in inv["declarations"].values():
        exact(item, "file kind lines type_sha256 source_sha256")
        seen[item["file"]] += 1
        check_hash(item["type_sha256"])
        if item["lines"] is not None:
            check_hash(item["source_sha256"])
            start, end = item["lines"]
            require(
                type(start) is int and type(end) is int and 1 <= start <= end,
                "invalid span",
            )
        else:
            require(item["source_sha256"] is None, "inconsistent source position")
    for name, source in inv["files"].items():
        exact(source, "sha256 blob")
        check_hash(source["sha256"])
        check_hash(source["blob"], length)
        counts = inv["counts"][name]
        exact(counts, "total internal")
        require(
            all(type(n) is int and n >= 0 for n in counts.values())
            and counts["total"] == counts["internal"] + seen[name],
            "incomplete declaration counts",
        )


def _span(row, messages, coverage):
    msg, start, end = row["message"], row["start"], row["end"]
    raw = messages[msg]
    require(
        type(start) is int and type(end) is int and 0 <= start < end <= len(raw),
        "invalid source span",
    )
    require(raw[start:end].decode("utf-8").strip(), "empty source unit")
    coverage[msg].append((start, end))
    return digest(raw[start:end])


def _example(link, rule):
    rows = rule["examples"]
    selected = []
    for k, expected in (("positive", True), ("negative", False)):
        i = link[k]
        require(
            type(i) is int and 0 <= i < len(rows) and rows[i]["expect"] is expected,
            "missing positive or negative example",
        )
        selected.append(rows[i])
    return digest(encoded(selected))


def evidence(plan, mapping, inv):
    inventory_check(inv)
    lex, _, review_digest = review(plan)
    rules = {r["id"]: r for r in lex["rules"]}
    messages = {"request": plan["request"].encode()}
    for i, qa in enumerate(plan["questions"], 1):
        messages["answer:" + str(i)] = qa["answer"].encode()
    exact(mapping, "units omissions excluded")
    excluded = mapping["excluded"]
    require(
        type(excluded) is dict
        and all(type(v) is str and v.strip() for v in excluded.values()),
        "exclusion needs a reason",
    )
    units = {}
    covered = set()
    linked = set()
    coverage = {key: [] for key in messages}
    for row in mapping["units"]:
        exact(row, "id message start end role links")
        uid = row["id"]
        require(
            re.fullmatch("U[0-9]{2,8}", uid) and uid not in units,
            "duplicate or invalid unit ID",
        )
        require(
            row["role"] in ("predicate", "caller")
            and type(row["links"]) is list
            and row["links"],
            "requirement without a declaration",
        )
        fragment = _span(row, messages, coverage)
        links = []
        pairs = set()
        for link in row["links"]:
            exact(link, "rule name positive negative")
            name, rid = link["name"], link["rule"]
            require((rid, name) not in pairs, "duplicate link")
            pairs.add((rid, name))
            item = inv["declarations"][name]
            require(
                item["lines"] and item["kind"] in ("def", "theorem"),
                "unresolved source location or kind",
            )
            links.append({**link, "examples_sha256": _example(link, rules[rid])})
            covered.add(rid)
            linked.add(name)
        units[uid] = {**row, "links": links, "fragment_sha256": fragment}
    require(units and covered == set(rules), "unlinked interview rule")
    require(
        linked.isdisjoint(excluded)
        and linked | set(excluded) == set(inv["declarations"]),
        "unlinked or missing public declaration",
    )
    for item in mapping["omissions"]:
        exact(item, "message start end reason")
        require(
            type(item["reason"]) is str and item["reason"].strip(),
            "unexplained omission",
        )
        _span(item, messages, coverage)
    for msg, spans in coverage.items():
        at = 0
        for start, end in sorted(spans):
            require(at == start, "gap or overlap in source text")
            at = end
        require(at == len(messages[msg]), "unassigned source text")
    return {
        "review_sha256": review_digest,
        "map_sha256": digest(encoded(mapping)),
        "messages": {m: digest(raw) for m, raw in messages.items()},
        "units": units,
        "excluded_count": len(excluded),
        "omitted_spans": len(mapping["omissions"]),
        "inventory": inv,
    }


def proposal(plan, mapping, inv, approver, previous):
    require(
        previous == "initial" or re.fullmatch("[0-9a-f]{64}", previous),
        "invalid predecessor",
    )
    return {
        "schema": "factory.approval.v1",
        "previous": previous,
        "approver": approver,
        "prepared_at": datetime.now(UTC).isoformat(),
        "evidence": evidence(plan, mapping, inv),
    }


def compare(record, current, commit):
    """Coverage alone says nothing about the correspondence of meaning."""
    inventory_check(current)
    require(current["commit"] == commit, "unexpected candidate commit")
    old = record["inventory"]
    before, after = old["declarations"], current["declarations"]
    missing = before.keys() - after.keys()
    new = after.keys() - before.keys()
    modified = {
        name for name in before.keys() & after.keys() if before[name] != after[name]
    }
    scope_changed = any(
        old[k] != current[k]
        for k in ("repository", "root", "scope_sha256", "object_format")
    )
    inputs_changed = any(
        old[k] != current[k]
        for k in ("toolchain", "exporter_sha256", "files", "counts")
    )
    states = {}
    for uid, unit in record["units"].items():
        names = {link["name"] for link in unit["links"]}
        if names & missing:
            state = "missing"
        elif names & modified or inputs_changed or scope_changed:
            state = "recheck"
        elif unit["role"] == "caller":
            state = "caller_pending"
        else:
            state = "linked"
        states[uid] = state
    return {
        "schema": "factory.trace.v1",
        "commit": commit,
        "status": "FAIL"
        if missing or new or modified or inputs_changed or scope_changed
        else "PASS",
        "scope_changed": scope_changed,
        "inputs_changed": inputs_changed,
        "missing_declarations": len(missing),
        "new_declarations": len(new),
        "modified_declarations": len(modified),
        "excluded_declarations": record["excluded_count"],
        "omitted_spans": record["omitted_spans"],
        "units": states,
        "caller_pending": sum(u["role"] == "caller" for u in record["units"].values()),
        "semantic_review": "not_assessed",
    }


def reference_basis(record, plan, checkpoint):
    """Export only a reproducible FactoryRules reference, never a human judgement."""
    lex, graphs, _ = review(plan)
    inv = record["inventory"]
    sha = digest(compile_lean(lex, graphs))
    require(inv["files"]["Design.lean"]["sha256"] == sha, "unbound reference")
    rules = {}
    for rule in lex["rules"]:
        rid = rule["id"]
        name = SCOPE + "." + rule["name"]
        item = inv["declarations"][name]
        require(
            item["file"] == "Design.lean" and item["kind"] == "def", "wrong declaration"
        )
        units = {
            uid: unit["role"]
            for uid, unit in record["units"].items()
            if any(x["rule"] == rid and x["name"] == name for x in unit["links"])
        }
        require("predicate" in units.values(), "missing predicate")
        rules[rid] = units
    return {
        "schema": "factory.reference.v1",
        "commit": inv["commit"],
        "source_sha256": sha,
        "glossary_sha256": digest(encode(lex)),
        "checkpoint_sha256": checkpoint,
        "rules": rules,
    }


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__)
    commands = p.add_subparsers(dest="action", required=True)
    prep = commands.add_parser("prepare", help="prepare a private unsigned statement")
    register = commands.add_parser(
        "append", help="record a signed approval on the ledger host"
    )
    check = commands.add_parser(
        "check", help="check against the latest trusted checkpoint"
    )
    for cmd in (prep, check):
        for arg in ("plan", "units", "inventory"):
            cmd.add_argument("--" + arg, type=Path, required=True)
        cmd.add_argument("--inventory-sha256", required=True)
        cmd.add_argument("--commit", required=True)
    for cmd in (register, check):
        for arg in ("db", "approval", "signature", "approvers"):
            cmd.add_argument("--" + arg, type=Path, required=True)
        cmd.add_argument("--checkpoint-sha256", required=cmd is check)
        cmd.add_argument("--checkpoint-signature", type=Path, required=cmd is check)
        cmd.add_argument("--auditors", type=Path, required=cmd is check)
    prep.add_argument("--approver", required=True)
    prep.add_argument(
        "--previous", required=True, help="prior trusted checkpoint digest or initial"
    )
    prep.add_argument("--out", required=True, type=Path)
    register.add_argument("--initial", action="store_true")
    check.add_argument(
        "--export-basis", type=Path, help="export a verified FactoryRules reference"
    )
    args = p.parse_args(argv)
    try:
        if args.action in ("prepare", "check"):
            inv = pinned_json(args.inventory, args.inventory_sha256)
            require(inv["commit"] == args.commit, "incorrect revision")
            plan, mapping = read_json(args.plan), read_json(args.units)
        if args.action == "prepare":
            obj = proposal(plan, mapping, inv, args.approver, args.previous)
            write_new(args.out, encoded(obj))
            print("UNSIGNED", digest(encoded(obj)))
            return 0
        document = read_json(args.approval)
        inventory_check(document["evidence"]["inventory"])
        signature = args.signature.read_bytes()
        proof = (args.checkpoint_sha256, args.checkpoint_signature, args.auditors)
        require(
            args.approval.read_bytes() == encoded(document), "non-canonical approval"
        )
        if args.action == "append":
            require(
                (not any(proof) if args.initial else all(proof)),
                "invalid checkpoint options",
            )
            snapshot = ledger.append(
                args.db,
                document,
                signature,
                args.approvers,
                initial=args.initial,
                previous=None if args.initial else proof,
            )
            sys.stdout.buffer.write(encoded(snapshot))
            return 0
        ledger.verify(args.db, document, signature, args.approvers, proof)
        record = document["evidence"]
        require(
            encoded(evidence(plan, mapping, record["inventory"])) == encoded(record),
            "stale interview",
        )
        report = compare(record, inv, args.commit)
        if args.export_basis and report["status"] == "PASS":
            basis = encoded(reference_basis(record, plan, args.checkpoint_sha256))
            write_new(args.export_basis, basis)
            report["basis_sha256"] = digest(basis)
        print(json.dumps(report, sort_keys=True))
        return 0 if report["status"] == "PASS" else 1
    except (
        OSError,
        sqlite3.Error,
        subprocess.SubprocessError,
        ValueError,
        KeyError,
        TypeError,
        IndexError,
        AttributeError,
    ):
        # Validation errors may contain raw questions, input examples, paths, or identities.
        print(
            json.dumps(
                {
                    "status": "FAIL",
                    "stage": args.action,
                    "error": "invalid_or_untrusted_evidence",
                }
            ),
            file=sys.stderr,
        )
        return 1


if __name__ == "__main__":
    sys.exit(main())
