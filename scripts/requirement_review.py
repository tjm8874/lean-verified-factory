"""Private two-stage interpretation of Lean. This module never executes supplied code."""

import hashlib
import hmac
import re
from collections import Counter

from requirement_data import decode, digest, encoded, exact, require
from requirement_ledger import signer

DOMAINS = ("Factory", "LeanRein")
LABELS = ("equal", "weaker", "stronger", "unrelated")
RATINGS = (*LABELS, "pending")
POLICY = {
    "total": 80,
    "per_domain_label": 10,
    "minimum_correct": 64,
    "weaker_minimum": 16,
    "stronger_minimum": 16,
}
FORBIDDEN = re.compile(
    r'--|/-|-/|["`#]|\b(?:example|theorem|axiom|sorry|admit|import|run_cmd|unsafe|extern|set_option)\b'
)


def sha(value):
    return type(value) is str and re.fullmatch("[0-9a-f]{64}", value)


def prose(value):
    return (
        type(value) is str and 0 < len(value.strip()) <= 16000 and "\x00" not in value
    )


def identity(value):
    return type(value) is str and re.fullmatch(
        r"[A-Za-z0-9][A-Za-z0-9@._+-]{0,127}", value
    )


def validate(study):
    exact(study, "schema mode salt reader judge development cases")
    require(
        study["schema"] == "factory.review.v1"
        and study["mode"] in ("development", "heldout")
        and sha(study["salt"])
        and type(study["cases"]) is list
        and 1 <= len(study["cases"]) <= 1000,
        "invalid study",
    )
    reviewers = (study["reader"], study["judge"])
    require(
        all(map(identity, reviewers)) and len(set(reviewers)) == 2,
        "distinct review principals required",
    )
    dev = study["development"]
    exact(dev, "authors families")
    for entries in dev.values():
        require(
            type(entries) is list
            and all(map(identity, entries))
            and len(entries) == len(set(entries)),
            "invalid exclusions",
        )
    counts = Counter()
    authors = {domain: set() for domain in DOMAINS}
    ids, examples = set(), set()
    for case in study["cases"]:
        exact(
            case,
            "id domain author family unit rule source_sha256 basis_sha256 comparison lean requirement gold",
        )
        key = case["id"]
        require(
            re.fullmatch("C[0-9]{3,8}", key)
            and key not in ids
            and re.fullmatch("R[0-9]{2,5}", case["rule"])
            and re.fullmatch("U[0-9]{2,8}", case["unit"]),
            "invalid or duplicate case",
        )
        ids.add(key)
        domain, gold = case["domain"], case["gold"]
        require(
            domain in DOMAINS
            and gold in LABELS
            and identity(case["author"])
            and identity(case["family"])
            and case["author"] not in reviewers,
            "invalid authorship or label",
        )
        require(
            sha(case["source_sha256"])
            and (case["basis_sha256"] is None or sha(case["basis_sha256"])),
            "missing source or basis",
        )
        lean = case["lean"]
        options = case["comparison"]
        if options is not None:
            exact(options, "allow_result glossary_sha256 bounds")
            require(
                sha(options["glossary_sha256"])
                and re.fullmatch(
                    r"true|false|0|[1-9][0-9]{0,8}", options["allow_result"]
                )
                and (options["bounds"] is None or type(options["bounds"]) is dict),
                "invalid comparison",
            )
        require(
            prose(lean)
            and re.search(r"\bdef\b", lean)
            and not FORBIDDEN.search(lean)
            and prose(case["requirement"]),
            "only a screened definition and its private requirement are permitted",
        )
        # The controller must inspect definitions for semantic hints and ensure faithful extraction.
        fingerprint = (lean.strip(), case["requirement"].strip())
        require(fingerprint not in examples, "duplicate example")
        examples.add(fingerprint)
        counts[domain, gold] += 1
        authors[domain].add(case["author"])
        if study["mode"] == "heldout":
            require(
                dev["authors"]
                and dev["families"]
                and case["author"] not in dev["authors"]
                and case["family"] not in dev["families"],
                "development overlap",
            )
    if study["mode"] == "heldout":
        require(
            authors["Factory"].isdisjoint(authors["LeanRein"]),
            "independent domain authors required",
        )
        require(
            len(ids) == POLICY["total"]
            and all(
                counts[d, k] == POLICY["per_domain_label"]
                for d in DOMAINS
                for k in LABELS
            ),
            "unbalanced evaluation",
        )


def handles(study):
    """Hide both the input order and labels encoded in case IDs."""
    salt = bytes.fromhex(study["salt"])
    context = bytes.fromhex(digest(encoded([study, POLICY])))
    keyed = {
        hmac.new(salt, context + case["id"].encode(), hashlib.sha256).hexdigest(): case
        for case in study["cases"]
    }
    require(len(keyed) == len(study["cases"]), "case collision")
    return dict(sorted(keyed.items()))


def reading_packet(cases):
    return {
        "schema": "factory.read.v1",
        "items": {key: case["lean"] for key, case in cases.items()},
    }


def open_answer(packet, role, identity, response, signature, allowed):
    """Verify the exact signed bytes, then bind the answers to the packet actually issued."""
    raw = response.read_bytes()
    key = signer(raw, signature.read_bytes(), allowed, identity, role)
    obj = decode(raw)
    exact(obj, "schema packet_sha256 answers")
    require(
        obj["schema"] == "factory." + role + ".v1"
        and obj["packet_sha256"] == digest(encoded(packet))
        and type(obj["answers"]) is dict
        and set(obj["answers"]) == set(packet["items"]),
        "stale or incomplete answer set",
    )
    return obj["answers"], digest(raw), key


def judgment_packet(cases, descriptions, receipt):
    items = {}
    for key, case in cases.items():
        text = descriptions[key]
        require(text is None or prose(text), "use null for a missing interpretation")
        items[key] = {"description": text, "requirement": case["requirement"]}
    return {"schema": "factory.compare.v1", "reading_sha256": receipt, "items": items}


def ratings(cases, descriptions, responses):
    labels = {}
    for key, case in cases.items():
        row = responses[key]
        exact(row, "label reason")
        label = row["label"]
        require(label in RATINGS and prose(row["reason"]), "invalid judgment")
        require(
            descriptions[key] is not None or label == "pending",
            "no interpretation to assess",
        )
        labels[case["id"]] = label
    return labels
