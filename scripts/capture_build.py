"""Capture a trusted Lake build and pin its inputs separately from its diagnostic log."""

import argparse
from pathlib import Path
import subprocess

from proof_diagnostics import source_files
from requirement_data import digest, encoded, require, write_new


def snapshot(root):
    root = root.resolve()
    files = {name: digest(text.encode()) for name, text in source_files(root).items()}
    for name in ("lakefile.lean", "lakefile.toml", "lean-toolchain", "lake-manifest.json"):
        path = root / name
        require(not path.is_symlink(), "invalid build input")
        if path.is_file():
            files[name] = digest(path.read_bytes())
    return files


def receipt(files, log, code):
    return encoded(dict(schema="factory.build.v1", inputs=files, log_sha256=digest(log), exit_code=code))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    before = snapshot(args.root)
    result = subprocess.run(["lake", "build"], cwd=args.root, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=1800)
    after = snapshot(args.root)
    # First-time Lake setup can create a manifest. Rebuild against that pinned file.
    if "lake-manifest.json" not in before and after.keys() - before.keys() == {"lake-manifest.json"}:
        require(before == {k: v for k, v in after.items() if k != "lake-manifest.json"}, "sources changed")
        before = after
        result = subprocess.run(["lake", "build"], cwd=args.root, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, timeout=1800)
        after = snapshot(args.root)
    require(before == after, "build inputs changed during capture")
    data = receipt(after, result.stdout, result.returncode)
    args.out.mkdir(mode=0o700)
    write_new(args.out / "build.log", result.stdout)
    write_new(args.out / "receipt.json", data)
    print(digest(data))
    return result.returncode


if __name__ == "__main__":
    raise SystemExit(main())
