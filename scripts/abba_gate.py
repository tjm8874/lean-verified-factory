#!/usr/bin/env python3
"""Interleaved ABBA Statistical Performance Gate (Gate 4).

Runs baseline command A and candidate command B in interleaved A-B-B-A order
for N pairs to cancel thermal throttling and background drift.
Parses a numeric metric (default: wall-clock seconds, lower is better) and
decides PASS/FAIL deterministically.
"""
from __future__ import annotations

import argparse
import json
import re
import statistics
import subprocess
import sys
import time


def run_once(cmd: str, metric_re: re.Pattern[str] | None) -> float:
    t0 = time.perf_counter()
    proc = subprocess.run(cmd, shell=True, text=True, capture_output=True)
    dt = time.perf_counter() - t0
    if proc.returncode != 0:
        raise RuntimeError(f"Command failed (rc={proc.returncode}): {cmd}\n{proc.stderr[:300]}")
    if metric_re is None:
        return dt
    m = metric_re.search(proc.stdout + "\n" + proc.stderr)
    if not m:
        raise RuntimeError(f"Metric regex did not match output of: {cmd}")
    return float(m.group(1))


def evaluate_abba(
    a_samples: list[float],
    b_samples: list[float],
    higher_is_better: bool,
    min_gain_pct: float,
    max_regression_pct: float,
) -> dict:
    med_a = statistics.median(a_samples)
    med_b = statistics.median(b_samples)
    if med_a == 0:
        gain_pct = 0.0
    elif higher_is_better:
        gain_pct = 100.0 * (med_b - med_a) / abs(med_a)
    else:
        gain_pct = 100.0 * (med_a - med_b) / abs(med_a)

    passed = gain_pct >= min_gain_pct and gain_pct >= -max_regression_pct
    return {
        "status": "PASS" if passed else "FAIL",
        "direction": "higher_is_better" if higher_is_better else "lower_is_better",
        "median_a": round(med_a, 6),
        "median_b": round(med_b, 6),
        "gain_pct": round(gain_pct, 3),
        "samples_a": [round(x, 6) for x in a_samples],
        "samples_b": [round(x, 6) for x in b_samples],
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Run interleaved A-B-B-A benchmark gate.")
    parser.add_argument("--cmd-a", required=True, help="Baseline command A")
    parser.add_argument("--cmd-b", required=True, help="Candidate command B")
    parser.add_argument("--pairs", type=int, default=3, help="Number of ABBA pairs (each pair runs A,B,B,A; default 3 -> 6 samples each)")
    parser.add_argument("--metric-regex", default=None, help="Regex with 1 capture group for numeric metric; defaults to wall seconds")
    parser.add_argument("--higher-is-better", action="store_true", help="Treat higher metric as faster (e.g. tok/s)")
    parser.add_argument("--min-gain-pct", type=float, default=0.0, help="Minimum required percentage gain (default 0.0)")
    parser.add_argument("--max-regression-pct", type=float, default=1.0, help="Maximum tolerated regression %% when min-gain-pct <= 0")
    parser.add_argument("--json", action="store_true", help="Emit JSON output")
    args = parser.parse_args()

    rx = re.compile(args.metric_regex) if args.metric_regex else None
    a_samples: list[float] = []
    b_samples: list[float] = []
    for _ in range(args.pairs):
        a_samples.append(run_once(args.cmd_a, rx))
        b_samples.append(run_once(args.cmd_b, rx))
        b_samples.append(run_once(args.cmd_b, rx))
        a_samples.append(run_once(args.cmd_a, rx))

    res = evaluate_abba(a_samples, b_samples, args.higher_is_better, args.min_gain_pct, args.max_regression_pct)
    if args.json:
        print(json.dumps(res, ensure_ascii=False, indent=2))
    else:
        print(
            f"ABBA {res['status']}: median A={res['median_a']} vs B={res['median_b']} "
            f"(gain={res['gain_pct']:+.2f}%, {res['direction']})"
        )
    return 0 if res["status"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
