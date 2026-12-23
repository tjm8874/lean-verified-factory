"""Batch diagnostics for trusted, immutable Lake roots. No cross-batch state."""

import argparse
import json
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from requirement_data import encoded, read_json, require

HELPER = Path(__file__).with_name("lean_worker.lean").resolve()


def worker(root, texts):
    with tempfile.TemporaryDirectory() as tmp:
        source, output = Path(tmp) / "inputs.json", Path(tmp) / "results.json"
        source.write_bytes(encoded(texts))
        result = subprocess.run(
            ["lake", "env", "lean", "--run", HELPER, source, output],
            cwd=root, timeout=300, text=True, capture_output=True, check=False,
        )
        require(result.returncode == 0, "Lean batch failed: " + (result.stderr or result.stdout)[-500:])
        verdicts, hits = read_json(output)
        require(type(verdicts) is list and len(verdicts) == len(texts)
                and all(type(v) is bool for v in verdicts)
                and type(hits) is int and 0 <= hits < len(texts), "invalid worker output")
        return verdicts, hits


def batch(root, texts, jobs=1):
    require(type(jobs) is int and 1 <= jobs <= 4, "invalid worker count")
    require(type(texts) is list and texts and all(type(t) is str for t in texts),
            "expected a nonempty array of sources")
    jobs = min(len(texts), jobs)
    results = [None] * len(texts)
    hits = 0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        groups = [pool.submit(worker, root, texts[k::jobs]) for k in range(jobs)]
        for k, future in enumerate(groups):
            rows, count = future.result()
            results[k::jobs] = rows
            hits += count
    return {"passed": results, "header_hits": hits, "workers": jobs}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("sources", type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    report = batch(args.root, read_json(args.sources), args.jobs)
    print(json.dumps(report))
    raise SystemExit(int(not all(report["passed"])))
