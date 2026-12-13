"""Build a private, versioned Go2Lean SDK and optionally cache LeanRein modules."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from go_roundtrip import (LEAN, LOCK, SDK, configure, hashes, require, resolve_revision,
                          run, sdk_hashes, validate_sdk)


def download(source, cache, *modules):
    for file in ("go.mod", "go.sum"):
        shutil.copyfile(source / file, cache / file)
    before = hashes(cache, ("go.mod", "go.sum"))
    result = run(cache, "go", "mod", "download", "-json", *modules)
    run(cache, "go", "mod", "verify")
    require(before == hashes(cache, before), "Go dependency locks changed during setup")
    return result


def prepare(sdk):
    if sdk.exists():
        validate_sdk(sdk)
        print("Reusing", sdk)
        return
    sdk.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=sdk.parent) as tmp:
        stage = Path(tmp)
        module = "github.com/kitproj/go2lean"
        info = json.loads(download(LOCK, stage, module))
        require(info["Path"] == module and info["Version"] == "v0.5.0", "unexpected Go2Lean module")
        (stage / "bin").mkdir()
        cli = stage / "bin/go2lean"
        run(stage, "go", "build", "-mod=readonly", "-trimpath", "-o", cli, module + "/cmd/go2lean")
        require(run(stage, cli, "version").strip() == "v0.5.0", "wrong go2lean version")
        lean = stage / "lean"
        shutil.copytree(Path(info["Dir"]) / "lean", lean)
        for path in (lean, *lean.rglob("*")):
            path.chmod(path.stat().st_mode | 0o200)
        require((lean / "lean-toolchain").read_text().strip() == LEAN, "Lean pin changed")
        run(lean, "lake", "build", "Go2Lean")
        (stage / "ready.json").write_text(json.dumps(sdk_hashes(stage), indent=2) + "\n")
        stage.rename(sdk)
    print("Built", sdk)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--sdk", type=Path, default=SDK)
    p.add_argument("--offline", action="store_true", help="use only installed tools and cached modules")
    p.add_argument("--repo", type=Path, help="trusted LeanRein checkout")
    p.add_argument("--revision", help="HEAD or 40-character commit (default: #19)")
    args = p.parse_args()
    configure(offline=args.offline)
    revision = resolve_revision(args.repo, args.revision)
    # Resolving the toolchain before the build also avoids an implicit elan install offline.
    if args.offline:
        run(LOCK, "elan", "which", "lean")
    require("version 4.36.0," in run(LOCK, "lean", "--version"), "Lean 4.36.0 required")
    prepare(args.sdk.resolve())
    if revision:
        with tempfile.TemporaryDirectory() as tmp:
            cache = Path(tmp)
            src = cache / "locks"
            src.mkdir()
            for name in ("go.mod", "go.sum"):
                (src / name).write_text(run(args.repo, "git", "show", revision + ":" + name))
            download(src, cache)
        print("Cached LeanRein dependencies", revision)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        sys.exit(f"Go setup failed: {exc}")
