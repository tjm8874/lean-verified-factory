"""A real, bounded Gate 4 workload for both arms of the review timing run."""

import fnmatch
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path.cwd() / "scripts"))
from check_immutable_core import DEFAULT_PROTECTED, match_protected

FILES = [
    f"{folder}/file{i}.py"
    for i in range(3200)
    for folder in (
        "docs",
        "tests",
        "scripts",
        "ci",
        ".github/workflows",
        "tests/goldens",
    )
]


def compiled():
    patterns = [re.compile(fnmatch.translate(p)).match for p in DEFAULT_PROTECTED]
    return [path for path in FILES if any(test(path) for test in patterns)]


def baseline():
    return match_protected(FILES, DEFAULT_PROTECTED)


if __name__ == "__main__":
    (mode,) = sys.argv[1:]
    if mode == "verify":
        if baseline() != compiled() or not 0 < len(baseline()) < len(FILES):
            raise SystemExit("Protection check outputs differ or controls are empty")
    else:
        print(len({"baseline": baseline, "compiled": compiled}[mode]()))
