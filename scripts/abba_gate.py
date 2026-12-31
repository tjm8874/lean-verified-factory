#!/usr/bin/env python3
"""Measure A-B-B-A blocks. Only the benchmark itself contributes to elapsed time."""
from __future__ import annotations

import argparse
from decimal import Decimal, InvalidOperation
from fractions import Fraction
import json
import math
import os
import re
import statistics
import subprocess
import sys
import time


def number(value):
    if isinstance(value, bool):
        raise ValueError("boolean metric")
    dec = Decimal(str(value))
    if not dec.is_finite() or not math.isfinite(float(dec)) or (dec and not float(dec)):
        raise ValueError("metric outside finite reporting range")
    return Fraction(dec)


def terminal_metric(stdout, sentinel):
    lines = stdout.splitlines()
    if not lines or not sentinel or not lines[-1].startswith(sentinel) or any(
            line.startswith(sentinel) for line in lines[:-1]):
        raise ValueError("expected one final metric record")
    pairs = json.loads(lines[-1][len(sentinel):], parse_float=Decimal,
                       parse_int=Decimal, object_pairs_hook=list)
    if not isinstance(pairs, list) or len(pairs) != 1 or not isinstance(pairs[0], tuple):
        raise ValueError("expected one metric field")
    key, value = pairs[0]
    if key != "metric" or not isinstance(value, Decimal):
        raise ValueError("expected a numeric metric")
    number(value)
    return value


def run_once(cmd, metric_re, *, sentinel=None, reset=None, verify=None, trial=0, arm=""):
    env = dict(os.environ, ABBA_ARM=arm, ABBA_TRIAL=str(trial))
    if reset:
        subprocess.run(reset, shell=True, check=True, env=env, capture_output=True)
    t0 = time.perf_counter()
    proc = subprocess.run(cmd, shell=True, text=True, capture_output=True, env=env, check=True)
    dt = time.perf_counter() - t0
    if verify:
        subprocess.run(verify, shell=True, check=True, env=env, text=True,
                       input=proc.stdout, capture_output=True)
    if sentinel is not None:
        return terminal_metric(proc.stdout, sentinel)
    if metric_re is None:
        return dt
    m = metric_re.search(proc.stdout + "\n" + proc.stderr)
    if not m or not m.groups():
        raise ValueError("missing metric capture")
    return Decimal(m.group(1))


def evaluate_abba(a_samples, b_samples, higher_is_better, min_gain_pct,
                  max_regression_pct, require_sigma=None):
    if not a_samples or len(a_samples) != len(b_samples):
        raise ValueError("expected nonempty paired samples")
    a, b = ([number(x) for x in group] for group in (a_samples, b_samples))
    med_a, med_b = statistics.median(a), statistics.median(b)
    if med_a <= 0:
        raise ValueError("baseline median must be positive")
    sign = 1 if higher_is_better else -1
    delta = sign * (med_b - med_a)
    threshold = max(number(min_gain_pct), -number(max_regression_pct))
    passed = 100 * delta >= threshold * med_a
    evidence = {}
    if require_sigma is not None:
        k = number(require_sigma)
        if k <= 0 or len(a) < 4 or len(a) % 2:
            raise ValueError("positive sigma and at least two complete ABBA blocks required")
        diffs = [sign * (b[i] + b[i+1] - a[i] - a[i+1]) / 2 for i in range(0, len(a), 2)]
        mean = statistics.mean(diffs)
        variance = statistics.variance(diffs) / len(diffs)
        significant = mean > 0 and mean ** 2 >= k ** 2 * variance
        passed = passed and significant
        evidence.update(blocks=len(diffs), require_sigma=float(k), significant=significant)
    return {
        "status": "PASS" if passed else "FAIL",
        "direction": "higher_is_better" if higher_is_better else "lower_is_better",
        "median_a": round(float(med_a), 6), "median_b": round(float(med_b), 6),
        "gain_pct": round(float(100 * delta / med_a), 3),
        "samples_a": [round(float(x), 6) for x in a],
        "samples_b": [round(float(x), 6) for x in b],
        **evidence,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cmd-a", required=True)
    parser.add_argument("--cmd-b", required=True)
    parser.add_argument("--pairs", type=int, default=3)
    metrics = parser.add_mutually_exclusive_group()
    metrics.add_argument("--metric-regex")
    metrics.add_argument("--metric-sentinel", help='Unique final stdout prefix before {"metric": number}')
    parser.add_argument("--higher-is-better", action="store_true")
    parser.add_argument("--min-gain-pct", default="0")
    parser.add_argument("--max-regression-pct", default="1")
    parser.add_argument("--require-sigma")
    parser.add_argument("--reset-cmd", help="Run before every sample outside the timer")
    parser.add_argument("--verify-cmd", help="Check each sample's stdout on stdin, exit zero on agreement")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    try:
        rx = re.compile(args.metric_regex) if args.metric_regex else None
        samples = {"A": [], "B": []}
        for block in range(args.pairs):
            for offset, arm in enumerate("ABBA"):
                samples[arm].append(run_once(
                    args.cmd_a if arm == "A" else args.cmd_b, rx, sentinel=args.metric_sentinel,
                    reset=args.reset_cmd, verify=args.verify_cmd, arm=arm, trial=4*block+offset))
        res = evaluate_abba(samples["A"], samples["B"], args.higher_is_better,
                            args.min_gain_pct, args.max_regression_pct, args.require_sigma)
    except (InvalidOperation, ValueError, OverflowError, subprocess.CalledProcessError, re.error) as exc:
        res = {"status": "FAIL", "reason": str(exc)}
    if args.json:
        print(json.dumps(res, indent=2, allow_nan=False))
    elif "reason" in res:
        print("ABBA FAIL:", res["reason"], file=sys.stderr)
    else:
        print(f"ABBA {res['status']}: median A={res['median_a']} vs B={res['median_b']} "
              f"(gain={res['gain_pct']:+.2f}%, {res['direction']})")
    return int(res["status"] != "PASS")


if __name__ == "__main__":
    sys.exit(main())
