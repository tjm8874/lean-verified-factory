#!/usr/bin/env python3
"""Run a private two-reader study. Never give the controller's study to either reviewer."""

import argparse
import json
import subprocess
import sys
from pathlib import Path

from requirement_data import digest, encoded, pinned_json, require, write_new
from requirement_review import (
    handles,
    judgment_packet,
    open_answer,
    ratings,
    reading_packet,
    validate,
)
from requirement_review_report import score


def parser():
    p = argparse.ArgumentParser(description=__doc__)
    commands = p.add_subparsers(dest="step", required=True)
    read = commands.add_parser("prepare", help="issue shuffled Lean-only items")
    compare = commands.add_parser(
        "compare", help="release the requirements after a signed reading"
    )
    report = commands.add_parser(
        "score", help="check both roles before joining machine results"
    )
    for cmd in (read, compare, report):
        cmd.add_argument("--study", type=Path, required=True)
        cmd.add_argument(
            "--study-sha256",
            required=True,
            help="independently registered before reading",
        )
        cmd.add_argument("--out", type=Path, required=True)
    for cmd in (compare, report):
        for field in ("reading", "reading-signature", "readers"):
            cmd.add_argument("--" + field, type=Path, required=True)
    for field in ("judgment", "judgment-signature", "judges"):
        report.add_argument("--" + field, type=Path, required=True)
    for value in ("machine", "prior"):
        report.add_argument("--" + value, type=Path)
        report.add_argument("--" + value + "-sha256")
    report.add_argument("--theorem-review", type=Path)
    report.add_argument("--theorem-review-sha256")
    return p


def optional(path, expected):
    require(
        (path is None) == (expected is None), "each optional record needs its own pin"
    )
    return pinned_json(path, expected) if path is not None else None


def execute(a):
    study = pinned_json(a.study, a.study_sha256)
    validate(study)
    cases = handles(study)
    reading = reading_packet(cases)
    if a.step == "prepare":
        return reading
    descriptions, read_hash, reader_key = open_answer(
        reading, "reading", study["reader"], a.reading, a.reading_signature, a.readers
    )
    packet = judgment_packet(cases, descriptions, read_hash)
    if a.step == "compare":
        return packet
    judgments, judge_hash, judge_key = open_answer(
        packet, "judgment", study["judge"], a.judgment, a.judgment_signature, a.judges
    )
    require(reader_key != judge_key, "reviewers must use distinct keys")
    labels = ratings(cases, descriptions, judgments)
    # Do not even open either side channel until both records are fixed.
    report = score(
        study,
        labels,
        optional(a.machine, a.machine_sha256),
        optional(a.prior, a.prior_sha256),
    )
    report["evidence"] = {
        "study_sha256": a.study_sha256,
        "reading_sha256": read_hash,
        "judgment_sha256": judge_hash,
        "machine_sha256": a.machine_sha256,
        "prior_sha256": a.prior_sha256,
    }
    review = optional(a.theorem_review, a.theorem_review_sha256)
    if a.theorem_review is not None:
        from theorem_review import review_index
        report["evidence"]["theorem_review_sha256"] = a.theorem_review_sha256
        report["evidence"]["fingerprints"] = review_index(review)
    return report


def main(argv=None):
    a = parser().parse_args(argv)
    try:
        result = execute(a)
        data = encoded(result)
        write_new(a.out, data)
        summary = (
            result["summary"] if a.step == "score" else {"items": len(result["items"])}
        )
        print(
            json.dumps(
                {"step": a.step, "output_sha256": digest(data), **summary},
                sort_keys=True,
            )
        )
        return 0
    except (
        OSError,
        subprocess.SubprocessError,
        ValueError,
        TypeError,
        KeyError,
        IndexError,
        AttributeError,
        RecursionError,
    ):
        print(
            json.dumps({"step": a.step, "error": "invalid_or_untrusted_review"}),
            file=sys.stderr,
        )
        return 1


if __name__ == "__main__":
    sys.exit(main())
