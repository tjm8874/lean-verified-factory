"""Shared tools for the Go-only round trip. Commands never run through a shell."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]
LOCK = ROOT / "repro/go-roundtrip"
SDK = Path.home() / ".cache/lean-verified-factory/go2lean-0.5.0-lean-4.36.0"
LEAN = "leanprover/lean4:v4.36.0"
PIN = "a2acdd40e7bee72412fe85c5d8f766e9b88030f2"
LIB = Path("lean/.lake/build/lib/lean")
FOUNDATIONS = {"propext", "Quot.sound", "Classical.choice"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def hashes(directory, files):
    return {name: sha(directory / name) for name in files}


def run(cwd, *cmd, data=None, env=None, expected=0, output=None):
    proc = subprocess.run(cmd, cwd=cwd, env=env, input=data, text=True, timeout=600,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    log = proc.stdout + proc.stderr
    if output:
        output.write_text(log)
    if proc.returncode != expected:
        raise RuntimeError(f"{cmd[0]} returned {proc.returncode}, expected {expected}\n{log[-3000:]}")
    return log if expected else proc.stdout


def configure(*, offline):
    os.environ.update(ELAN_TOOLCHAIN=LEAN, LEAN_PATH="", GOENV="off", GOWORK="off",
                      GOTOOLCHAIN="local", GOFLAGS="", GOTELEMETRY="off", GIT_NO_REPLACE_OBJECTS="1")
    if offline:
        os.environ.update(GOPROXY="off", GONOPROXY="none", GOVCS="*:off", GOSUMDB="off")
    for key in ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_OBJECT_DIRECTORY",
                "GIT_ALTERNATE_OBJECT_DIRECTORIES", "GOOS", "GOARCH"):
        os.environ.pop(key, None)


def resolve_revision(repo, revision):
    if not repo:
        require(revision is None, "--revision requires --repo")
        return None
    revision = PIN if revision is None else revision
    if revision == "HEAD":
        revision = run(repo, "git", "rev-parse", "--verify", "HEAD").strip()
    require(re.fullmatch("[0-9a-f]{40}", revision) and
            run(repo, "git", "cat-file", "-t", revision).strip() == "commit",
            "expected HEAD or a full LeanRein commit SHA")
    return revision


def sdk_hashes(sdk):
    lib = sdk / LIB
    files = [lib / "Go2Lean.olean", *sorted((lib / "Go2Lean").rglob("*.olean"))]
    require(len(files) > 1, "missing Go2Lean modules")
    return hashes(sdk, ["bin/go2lean", *(p.relative_to(sdk).as_posix() for p in files)])


def validate_sdk(sdk):
    receipt = sdk / "ready.json"
    require(receipt.is_file(), f"run scripts/setup_go_roundtrip.py first (missing {receipt})")
    require(json.loads(receipt.read_text()) == sdk_hashes(sdk), "Go2Lean SDK changed")


def use_sdk(sdk):
    validate_sdk(sdk)
    os.environ["PATH"] = str(sdk / "bin") + os.pathsep + os.environ["PATH"]
    return sdk / LIB


def environment(d, lib, *imports):
    return dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (d, *imports, lib))))


def compile_lean(d, lib, module):
    return run(d, "lean", "-DwarningAsError=true", "-o", module + ".olean", module + ".lean", env=environment(d, lib))


def extract(d, lib, package, root):
    run(package.parent, "go2lean", "gen", "-lean", str(d), "-root", root, "./" + package.name)
    compile_lean(d, lib, root + "/Gen/Policy")
    # The generated Proofs/ templates are not part of the proof or its imports.
    shutil.rmtree(d / root / "Proofs")
    (d / (root + ".lean")).unlink()


def generate(d, lib, cwd, files):
    """Require a second, fresh emission to produce identical files and vectors."""
    def emit():
        values = run(cwd, "lean", "--run", str(d / "Emit.lean"), env=environment(d, lib))
        return values, hashes(cwd, files)
    first = emit()
    for name in files:
        (cwd / name).unlink()
    require(emit() == first, "nondeterministic Lean generator")
    (d / "vectors.txt").write_text(first[0])
    return first[0]


def audit_axioms(log, theorems, axiom_free):
    audited = {}
    for name in theorems:
        lines = [line for line in log.splitlines() if line.startswith(f"'{name}' ")]
        require(len(lines) == 1, f"missing or duplicate axiom report for {name}")
        if lines[0] == f"'{name}' does not depend on any axioms":
            audited[name] = []
            continue
        match = re.fullmatch(re.escape(f"'{name}'") + r" depends on axioms: \[([^\]]+)\]", lines[0])
        require(match and name not in axiom_free and set(match[1].split(", ")) <= FOUNDATIONS,
                f"unexpected assumptions: {lines[0]}")
        audited[name] = match[1].split(", ")
    return audited


def prove(d, lib, names, axiom_free, model_log=""):
    log = model_log + compile_lean(d, lib, "Bridge")
    (d / "axioms.txt").write_text(log)
    axioms = audit_axioms(log, names, axiom_free)
    # Export only the named theorems and their transitive dependencies.
    tools = Path(run(d, "lean", "--print-prefix").strip()) / "bin"
    export = d / "proof.ndjson"
    with export.open("wb") as stream:
        subprocess.run([tools / "leanexport", "Bridge", "--", *names], cwd=d,
                       env=environment(d, lib), stdout=stream, check=True, timeout=300)
    check = d / "con-ron.log"
    run(d, tools / "con-ron", "--verified", "--jobs=2", export, output=check)
    match = re.search(r"^con-ron: accepted ([1-9][0-9]*) declarations \(--verified\)$",
                      check.read_text(), re.MULTILINE)
    require(match, "missing con-ron acceptance")
    return {"axioms": axioms, "con_ron_verified_declarations": int(match[1])}


def reject_bridge(d, lib, lhs, log):
    failure = run(d, "lean", "Bridge.lean", env=environment(d, lib), expected=1, output=log)
    require(re.search(r"^Bridge\.lean:\d+:\d+: error: Tactic `rfl` failed: The left-hand side\n  "
                      + re.escape(lhs) + r"(?: |\n)", failure, re.MULTILINE)
            and "timeout" not in failure.lower(), f"unexpected proof failure: {failure[-1500:]}")
