#!/usr/bin/env python3
"""Optional complete local suite for Gate 3. Missing, repeated and skipped tests all fail."""

import argparse
import io
import multiprocessing
import sys
import time
import unittest
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path


def identifiers(suite):
    for test in suite:
        if isinstance(test, unittest.TestSuite):
            yield from identifiers(test)
        else:
            yield test.id()


def batches(expected):
    groups = defaultdict(list)
    for name in expected:
        # Only split the slow, independent Lean integrations with per-method temp dirs.
        # Other modules retain their normal class and module fixtures.
        key = (
            name
            if name.startswith(
                (
                    "test_lean_design.LeanIntegrationTests.",
                    "test_spec_delta.ProofTests.",
                )
            )
            else name.split(".", 1)[0]
        )
        groups[key].append(name)

    def priority(key):
        heavy = (
            "test_diff_cli_fixed_candidate_and_previous",
            "test_build_check_revise_and_detect_edit",
            "test_requirement_trace",
            "test_pinned_loopguards",
        )
        return (
            key.rsplit(".", 1)[-1] not in heavy,
            not key.startswith(("test_lean", "test_spec_delta")),
            key,
        )

    return [groups[k] for k in sorted(groups, key=priority)]


class RecordingResult(unittest.TextTestResult):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.started = []

    def startTest(self, test):
        self.started.append(test.id())
        super().startTest(test)


def execute(names):
    stream = io.StringIO()
    with redirect_stdout(stream), redirect_stderr(stream):
        loader = unittest.TestLoader()
        suite = loader.loadTestsFromNames(names)
        runner = unittest.TextTestRunner(
            stream=stream, resultclass=RecordingResult, verbosity=2
        )
        result = runner.run(suite)
    passed = result.wasSuccessful() and not result.skipped and not loader.errors
    return result.started, passed, stream.getvalue()


def complete(expected, results):
    requested = Counter(expected)
    actual = Counter(name for started, _, _ in results for name in started)
    return (
        bool(requested)
        and all(n == 1 for n in requested.values())
        and actual == requested
        and all(passed for _, passed, _ in results)
    )


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, choices=range(1, 9), default=4)
    args = p.parse_args()
    start = time.perf_counter()
    loader = unittest.TestLoader()
    expected = list(identifiers(loader.discover(str(Path.cwd() / "tests"))))
    if loader.errors or not expected or len(set(expected)) != len(expected):
        print("Incomplete or duplicate test discovery", *loader.errors, file=sys.stderr)
        return 1
    with ProcessPoolExecutor(
        max_workers=args.jobs, mp_context=multiprocessing.get_context("spawn")
    ) as pool:
        results = list(pool.map(execute, batches(expected)))
    for _, _, log in results:
        print(log, end="")
    passed = complete(expected, results)
    print(
        f"Factory suite ran {sum(len(names) for names, _, _ in results)}/{len(expected)} tests in {time.perf_counter() - start:.3f}s"
    )
    print(
        "FULL SUITE PASS"
        if passed
        else "FULL SUITE FAIL (check coverage, failures and skips)"
    )
    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main())
