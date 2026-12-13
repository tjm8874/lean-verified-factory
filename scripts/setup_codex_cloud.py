"""Prepare the Linux tools for #16–#20. Only this stage needs network access."""

import argparse
import concurrent.futures
import hashlib
import json
import os
import platform
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from check_leanrein import REV as REIN
from check_roundtrip import ANNEAL, require
from check_vram import REV as SONIC
from vram_extension import MODEL, PATCH

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "repro/codex-cloud"
EXT = "333ea594b2be2b95ccbd22acf592ef60db92be93"
LEAVES = "2730497f86a113e2c5eaf3e0f071756ed9b88d6d"
REVISIONS = {
    16: "06e3b4695be738e3e177ea6cc8418f8c790408ec",
    17: "a4295c75ada5b3c9795ca9ec53110f97ef18b09b",
    18: "4fb59c4b3b8941ee2614081ed0b76f0b16af5915",
    19: "9a357dee88ed9abc2df789793de75d9921877cdc",
    20: "cecf948520a255191a25c430cd03d1738f81a2fe",
}
RUST = "f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1"
TARGET = "x86_64-unknown-linux-gnu"
GO2LEAN = "github.com/kitproj/go2lean"
GO_SUM = "h1:4acdKvCBU49KLMgPV6nd/k01DrSaFFMLWAQ+BkvzCaQ="
REIN_MODULES = {
    "sqlite": ("v1.64.0", "6a88625bbbb68b6e93f486ee2a6b04e00126e683"),
    "libc": ("v1.80.1", "612e8b0f2f1b1923d5c24c08bc233722500499cd"),
}
LIB = "model/.lake/build/lib/lean"
CHECKOUTS = {"anneal": ANNEAL, "extension": EXT, "LeanSonic": SONIC, "LeanRein": REIN, "Factory": REVISIONS[20]}
CACHE = Path(os.environ.get("FACTORY_CLOUD_HOME", Path.home() / ".cache/lean-verified-factory"))
INSTALL = "xdg/anneal/toolchain"


def digest(file):
    with file.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def run(directory, *cmd, env=None, capture=False):
    return subprocess.run(cmd, cwd=directory, env=env, check=True, text=True,
                          stdout=subprocess.PIPE if capture else None).stdout


def git(directory, *args):
    return run(directory, "git", *args, capture=True).strip()


def check_patch():
    patch = DATA / "checked-div.patch"
    require(digest(patch) == PATCH and (DATA / "checked-div.patch.sha256").read_text()
            == f"{PATCH}  checked-div.patch\n", "checked-div.patch digest mismatch")
    return patch


def checkout(directory, repo, rev, depth=1):
    """Fetch a single immutable revision. Never reset an existing checkout."""
    if not directory.exists():
        with tempfile.TemporaryDirectory(dir=directory.parent) as tmp:
            src = Path(tmp) / "src"
            run(tmp, "git", "init", "-q", src)
            run(src, "git", "fetch", "--no-tags", f"--depth={depth}", f"https://github.com/{repo}.git", rev)
            run(src, "git", "checkout", "--quiet", "--detach", rev)
            src.rename(directory)
    check_checkout(directory, rev)


def check_checkout(directory, rev):
    require(git(directory, "rev-parse", "HEAD") == rev and not git(directory, "status", "--porcelain"),
            f"changed checkout at {directory}, use a fresh --cache")


def prepare_extension(pin, directory):
    # Reconstruct the exact commit even when the fork is unreachable. The commit
    # object includes its original author, timestamp, parent and expected tree.
    patch = check_patch()
    if not directory.exists():
        with tempfile.TemporaryDirectory(dir=directory.parent) as tmp:
            src = Path(tmp) / "src"
            run(tmp, "git", "clone", "--quiet", "--no-hardlinks", "--no-checkout", pin, src)
            run(src, "git", "checkout", "--quiet", "--detach", ANNEAL)
            run(src, "git", "apply", "--index", patch)
            rev = git(src, "hash-object", "-t", "commit", "-w", DATA / "anneal.commit")
            require(rev == EXT and git(src, "rev-parse", rev + "^") == ANNEAL and
                    git(src, "write-tree") == git(src, "rev-parse", rev + "^{tree}"),
                    "patched tree does not reproduce the fork commit")
            run(src, "git", "checkout", "--quiet", "--detach", rev)
            src.rename(directory)
    check_checkout(directory, EXT)


def fetch(directory, entry):
    expected, url = entry.split()
    require(url.startswith("https://") and len(expected) == 64, "invalid download lock")
    archive = directory / url.rsplit("/", 1)[1]
    if not archive.exists():
        partial = archive.with_suffix(archive.suffix + ".part")
        print("Fetching", archive.name, flush=True)
        run(directory, "curl", "--fail", "--silent", "--show-error", "--location",
            "--proto", "=https", "--retry", "4", "--retry-all-errors", "--connect-timeout", "30",
            "--max-time", "900", "--output", partial, url)
        require(digest(partial) == expected, f"unexpected download digest for {archive.name}")
        partial.replace(archive)
    else:
        require(digest(archive) == expected, f"bad cache entry {archive}")
    return archive


def extract(archive, dest, strip=1, *members):
    dest.mkdir(exist_ok=True)
    run(dest, "tar", "--no-same-owner", f"--strip-components={strip}", "-xf", archive, *members)


def toolchain(cache):
    roots = list((cache / INSTALL).glob("*/rust/bin/rustc"))
    require(len(roots) == 1, "expected exactly one installed Anneal distribution")
    return roots[0].parents[2]


def environment(cache, jobs, *, bootstrap=None):
    """Keep the verifier's pinned Lean separate from the Lean running Go2Lean."""
    rust = bootstrap if bootstrap else toolchain(cache) / "rust"
    env = dict(os.environ)
    for var in ("RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "RUSTC", "RUSTC_WRAPPER",
                "RUSTC_WORKSPACE_WRAPPER", "RUSTDOC", "LEAN_PATH", "LEAN_SYSROOT",
                "VRAM_ANNEAL_EXTENSION", "VRAM_ANNEAL_BIN", "ELAN_TOOLCHAIN", "GOROOT"):
        env.pop(var, None)
    paths = [cache / "bin", cache / "go/bin", cache / "lean/bin", rust / "bin"]
    env.update(PATH=os.pathsep.join([*map(str, paths), env["PATH"]]),
               XDG_CACHE_HOME=str(cache / "xdg"), ANNEAL_DIR=str(cache / "anneal"),
               CARGO_HOME=str(cache / "cargo"), CARGO_TARGET_DIR=str(cache / "target"),
               CARGO_BUILD_JOBS=str(jobs), CARGO_PROFILE_DEV_DEBUG="0", CARGO_INCREMENTAL="0",
               GOCACHE=str(cache / "go-build"), GOPATH=str(cache / "gopath"), GOENV="off",
               GOBIN=str(cache / "bin"), GOMODCACHE=str(cache / "gopath/pkg/mod"),
               GOTOOLCHAIN="local", GO111MODULE="on", GOFLAGS="", GOWORK="off",
               GOMAXPROCS=str(jobs), LEAN_NUM_THREADS=str(jobs), PYTHONDONTWRITEBYTECODE="1",
               GIT_TERMINAL_PROMPT="0")
    return env


def build_capture(src, target, rust, env, *, cli=False):
    flags = ["-Lnative=" + str(rust / "lib"), "-Clink-args=-Wl,-rpath," + str(rust / "lib")]
    build_env = dict(env, RUSTC=str(rust / "bin/rustc"), CARGO_TARGET_DIR=str(target),
                     CARGO_ENCODED_RUSTFLAGS="\x1f".join(flags))
    extra = ["-p", "cargo-anneal"] if cli else []
    run(src, "cargo", "build", "--locked", "--release", "-p", "anneal-rustc-capture",
        *extra, env=build_env)


def install_anneal(cache, archives, jobs):
    """Use the pinned upstream Linux packer and setup verifier without Nix."""
    src = cache / "anneal"
    with tempfile.TemporaryDirectory(dir=cache) as tmp:
        scratch = Path(tmp)
        rust, lean = scratch / "compiler", scratch / "lean435"
        for name in ("cargo", "rustc", "rust-std", "rustc-dev", "llvm-tools"):
            bundle = f"{name}-nightly-{TARGET}"
            component = {"rust-std": "rust-std-" + TARGET, "llvm-tools": "llvm-tools-preview"}.get(name, name)
            extract(archives[bundle + ".tar.xz"], rust, 2, f"{bundle}/{component}")
        extract(archives["lean-4.35.0-linux.tar.zst"], lean)
        env = environment(cache, jobs, bootstrap=rust)
        # Build scripts also invoke rustc from Cargo's rustlib search path.
        env["LD_LIBRARY_PATH"] = os.pathsep.join(filter(None, [str(rust / "lib"), env.get("LD_LIBRARY_PATH")]))
        require(RUST in run(src, "rustc", "-vV", env=env, capture=True), "unexpected Rust toolchain")
        build_capture(src, scratch / "capture", rust, env)
        run(src, "cargo", "build", "--locked", "-p", "cargo-anneal", env=env)
        archive = scratch / "omnibus.tar.zst"
        run(src, "bash", "ci/pack_omnibus_archive.sh", "--platform", "linux", "--anneal-root", src,
            "--rust-toolchain", rust, "--lean-toolchain", lean, "--lean-exec", lean / "bin/lean",
            "--rustc-capture-bin", scratch / "capture/release/anneal-rustc-capture",
            "--libz", "/usr/lib/x86_64-linux-gnu/libz.so.1",
            "--libgcc-s", "/usr/lib/x86_64-linux-gnu/libgcc_s.so.1",
            "--work-dir", scratch / "pack", "--prebuild-jobs", str(jobs),
            "--zstd-jobs", str(jobs), "--output-archive", archive, env=env)
        run(src, cache / "target/debug/cargo-anneal", "setup", "--local-archive", archive, env=env)


def check_module(info, module, version, sums):
    require(info["Path"] == module and info["Version"] == version
            and f"{module} {version} {info['Sum']}" in sums
            and f"{module} {version}/go.mod {info['GoModSum']}" in sums,
            f"module does not match LeanRein/go.sum: {module}@{version}")


def stage_leanrein_modules(cache, env):
    """Prepare the two large Go modules from their pinned upstream Git tags."""
    rein = cache / "LeanRein"
    sums = set((rein / "go.sum").read_text().splitlines())
    with tempfile.TemporaryDirectory(dir=cache) as tmp:
        root = Path(tmp)
        # Use the module ZIP implementation shipped in the hash-checked Go SDK.
        helper = root / "helper"
        shutil.copytree(cache / "go/src/cmd/vendor/golang.org/x/mod", helper)
        (helper / "go.mod").write_text("module golang.org/x/mod\n\ngo 1.27.0\n")
        zip_tool = root / "modzip"
        run(helper, "go", "build", "-mod=readonly", "-o", zip_tool, DATA / "modzip.go",
            env=dict(env, GOPROXY="off"))
        proxy = root / "proxy"
        for name, (version, revision) in REIN_MODULES.items():
            module = "modernc.org/" + name
            source = root / name
            print(f"Staging {module}@{version} from GitLab", flush=True)
            run(root, "git", "-c", "advice.detachedHead=false", "clone", "--quiet", "--single-branch",
                "--depth=1", "--branch", version, f"https://gitlab.com/cznic/{name}.git", source, env=env)
            check_checkout(source, revision)
            dest = proxy / module / "@v"
            dest.mkdir(parents=True)
            stamp = git(source, "show", "-s", "--format=%cI", revision)
            (dest / (version + ".info")).write_text(json.dumps({"Version": version, "Time": stamp}))
            shutil.copyfile(source / "go.mod", dest / (version + ".mod"))
            run(root, zip_tool, module, version, source, revision, dest / (version + ".zip"), env=env)
            data = run(rein, "go", "mod", "download", "-json", f"{module}@{version}",
                       env=dict(env, GOPROXY=proxy.as_uri()), capture=True)
            check_module(json.loads(data), module, version, sums)
    check_checkout(rein, REIN)


def install_go(cache, env):
    run(cache, "go", "install", GO2LEAN + "/cmd/go2lean@v0.5.0", env=env)
    require(GO_SUM in run(cache, "go", "version", "-m", cache / "bin/go2lean",
                          env=env, capture=True), "unexpected Go2Lean module")
    model = cache / "model"
    if not model.exists():
        shutil.copytree(cache / "gopath/pkg/mod" / (GO2LEAN + "@v0.5.0/lean"), model)
        run(cache, "chmod", "-R", "u+w", model)
    run(model, "lake", "build", "Go2Lean", env=env)
    # Populate the module cache for the actual Go entry points used by #19.
    run(cache / "LeanRein", "go", "list", "-deps", "-test", "./internal/store", "./internal/policy",
        env=env, capture=True)


def validate(cache):
    check_patch()
    for folder, rev in CHECKOUTS.items():
        check_checkout(cache / folder, rev)
    for rev in [LEAVES, *REVISIONS.values()]:
        git(cache / "Factory", "cat-file", "-e", rev + "^{commit}")
    tc = toolchain(cache)
    paths = [tc / name for name in ("bin/anneal-rustc-capture", "lean/bin/lean", "rust/bin/rustc",
                                    "rust/bin/cargo", "share/anneal/prebuilt/lib/Trusted.olean")]
    paths += [cache / name for name in ("lean/bin/lean", "go/bin/go", "bin/go2lean",
                                        LIB + "/Go2Lean.olean", "target/debug/cargo-anneal",
                                        "ext-target/release/cargo-anneal",
                                        "ext-target/release/anneal-rustc-capture")]
    return {"checkouts": CHECKOUTS, "downloads": digest(DATA / "downloads.lock"),
            "patch": PATCH, "model": MODEL,
            "tools": {str(f.relative_to(cache)): digest(f) for f in paths}}


def ready(cache):
    manifest = cache / "ready.json"
    require(manifest.is_file(), f"run scripts/setup_codex_cloud.py --cache {cache} first")
    expected = json.loads(manifest.read_text())
    require(validate(cache) == expected, "setup inputs changed, use a fresh --cache")
    return expected


def setup(cache, jobs, *, leanrein_gitlab=False):
    check_patch()
    if (cache / "ready.json").is_file():
        ready(cache)
        return
    for name in ("git", "curl", "cc", "tar", "jq", "zstd", "xz", "dpkg-deb", "sha256sum"):
        require(shutil.which(name), f"missing system prerequisite {name}")
    downloads = cache / "downloads"
    downloads.mkdir(exist_ok=True)
    entries = (DATA / "downloads.lock").read_text().splitlines()
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        archives = {f.name: f for f in pool.map(lambda entry: fetch(downloads, entry), entries)}
    checkout(cache / "Factory", "tjm8874/lean-verified-factory", REVISIONS[20], depth=15)
    checkout(cache / "anneal", "google/anneal", ANNEAL)
    prepare_extension(cache / "anneal", cache / "extension")
    checkout(cache / "LeanSonic", "tjm8874/LeanSonic", SONIC)
    checkout(cache / "LeanRein", "tjm8874/LeanRein", REIN)
    (cache / "bin").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=cache) as tmp:
        run(cache, "dpkg-deb", "-x", archives["patchelf_0.18.0-1.1build1_amd64.deb"], tmp)
        shutil.copy2(Path(tmp) / "usr/bin/patchelf", cache / "bin/patchelf")
        for name, file in (("go", "go1.27.5.linux-amd64.tar.gz"), ("lean", "lean-4.36.0-linux.tar.zst")):
            if not (cache / name).exists():
                extract(archives[file], Path(tmp) / name)
                (Path(tmp) / name).rename(cache / name)
    if not (cache / INSTALL).exists() or not any((cache / INSTALL).glob("*/rust/bin/rustc")):
        install_anneal(cache, archives, jobs)
    env = environment(cache, jobs)
    build_capture(cache / "extension", cache / "ext-target", toolchain(cache) / "rust", env, cli=True)
    if leanrein_gitlab:
        stage_leanrein_modules(cache, env)
    install_go(cache, env)
    ready_file = cache / "ready.tmp"
    ready_file.write_text(json.dumps(validate(cache), indent=2) + "\n")
    ready_file.replace(cache / "ready.json")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, default=CACHE)
    parser.add_argument("--jobs", type=int, choices=range(1, 5), default=2)
    parser.add_argument("--leanrein-gitlab", action="store_true",
                        help="fetch LeanRein's SQLite and libc from their pinned GitLab tags")
    args = parser.parse_args()
    require(sys.version_info >= (3, 11) and platform.system() == "Linux" and platform.machine() == "x86_64"
            and platform.libc_ver()[0] == "glibc", "use Python 3.11+ on x86_64 Linux with glibc")
    import fcntl

    cache = args.cache.expanduser().resolve()
    require(not cache.is_relative_to(ROOT), "choose a cache outside the Factory checkout")
    cache.mkdir(parents=True, exist_ok=True)
    with (cache / "setup.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        setup(cache, args.jobs, leanrein_gitlab=args.leanrein_gitlab)
    print("Ready", cache / "ready.json")


if __name__ == "__main__":
    main()
