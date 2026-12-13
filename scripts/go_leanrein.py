"""Check the generated and live LeanRein policies on a disposable commit archive."""
from contextlib import contextmanager
from itertools import product
from pathlib import Path
import shutil
import subprocess
import tarfile

from go_roundtrip import ROOT, compile_lean, extract, generate, hashes, prove, reject_bridge, require, run

EX = ROOT / "examples/leanrein"
NAMES = ("budget_live", "budget_generated", "effect_live", "effect_generated", "budget_math")
STORE = ("go", "test", "-mod=readonly", "./internal/store", "-run", "^TestFactoryStore$", "-count=1", "-v")
POLICY = "internal/policy/budget.go"
LEDGER = "internal/store/ledger.go"
LIVE = "Live/Gen/Policy.lean"


def check_live_model(src, d, lib):
    extract(d, lib, src / "internal/policy", "Live")
    require((d / LIVE).read_text() ==
            (src / "spec/LeanRein/Gen/Policy.lean").read_text().replace("LeanRein.Policy", "Live.Policy"),
            "fresh go2lean extraction differs from committed LeanRein model")


def archive(repo, revision, d):
    src = d / "downstream"
    src.mkdir()
    path = d / "source.tar"
    with path.open("xb") as stream:
        subprocess.run(["git", "archive", "--format=tar", revision], cwd=repo, stdout=stream,
                       check=True, timeout=120)
    with tarfile.open(path) as tar:
        require(all(m.isdir() or m.isfile() for m in tar), "expected a link-free LeanRein archive")
        tar.extractall(src, filter="data")
    require((src / "go.mod").read_text().splitlines()[0] == "module github.com/tjm8874/LeanRein",
            "not a LeanRein module")
    return src


@contextmanager
def mutated(path, old, new):
    original = path.read_bytes()
    require(original.count(old.encode()) == 1, f"{path.name}: mutation site changed")
    try:
        path.write_bytes(original.replace(old.encode(), new.encode()))
        yield
    finally:
        path.write_bytes(original)


def counts(vectors):
    rows = [line.split() for line in vectors.splitlines()]
    require(all(r and r[-1] in ("true", "false") for r in rows), "invalid LeanRein result")
    budgets = {tuple(r[1:4]) for r in rows if r[0] == "B" and len(r) == 5}
    flags = {r[1] for r in rows if r[0] == "A" and len(r) == 3}
    amounts = tuple(map(str, (0, 1, 2, 3, 40, 60, 61, 100, 101, 2**63 - 2, 2**63 - 1)))
    require(len(rows) == 1459 and budgets == set(product(amounts, repeat=3))
            and flags == set(map(str, range(128))),
            "incomplete or duplicate LeanRein inputs")
    return len(budgets), len(flags)


def verify(repo: Path, revision, lib, d):
    d.mkdir()
    src = archive(repo, revision, d)
    probe = src / "factoryprobe"
    probe.mkdir()
    (probe / "policy").mkdir()
    shutil.copyfile(EX / "probe.go.in", probe / "main.go")
    test = src / "internal/store/factory_test.go"
    require(not test.exists(), "Store test name collision")
    shutil.copyfile(EX / "store_test.go.in", test)
    for name in ("Rules.lean", "Bridge.lean", "Emit.lean"):
        shutil.copyfile(EX / name, d / name)
    compile_lean(d, lib, "Rules")
    vectors = generate(d, lib, probe, ["policy/policy.go"])
    budget, auth = counts(vectors)
    extract(d, lib, probe / "policy", "Generated")

    def normal(label):
        check_live_model(src, d, lib)
        proof = prove(d, lib, NAMES, NAMES[:4])
        comparison = run(src, "go", "run", "-mod=readonly", "./factoryprobe", data=vectors)
        require(comparison.strip() == f"map[A:{auth} B:{budget}]", "probe counts disagree")
        tests = run(src, *STORE)
        require("--- PASS: TestFactoryStore (" in tests, tests)
        (d / (label + ".log")).write_text(comparison + tests)
        return proof

    original = normal("baseline")
    sources = hashes(src, [POLICY, LEDGER, "go.mod", "go.sum"])
    with mutated(src / POLICY, "req <= dbProjCap-used", "req < dbProjCap-used"):
        extract(d, lib, src / "internal/policy", "Live")
        reject_bridge(d, lib, "pure (decide (r < c - u))", d / "budget-negative.log")
    site = "if !policy.AllowProjectBudget(int(effProj)"
    with mutated(src / LEDGER, site, site.replace("if ", "if false && ")):
        failure = run(src, *STORE, expected=1, output=d / "ledger-negative.log")
        require("--- FAIL: TestFactoryStore (" in failure and
                "rejected reservation changed outcome b: <nil> [1 40 0] -> [2 101 0]" in failure
                and "timeout" not in failure.lower(), f"unexpected Store failure: {failure[-1200:]}")
    require(hashes(src, sources) == sources, "LeanRein restoration failed")
    require(normal("restored") == original, "LeanRein proof changed after restoration")
    files = ["Bridge.lean", "Rules.lean", "Emit.lean", "vectors.txt", "Live/Gen/Policy.lean",
             "Generated/Gen/Policy.lean", "downstream/factoryprobe/policy/policy.go",
             "downstream/internal/policy/policy.go", "downstream/internal/store/factory_test.go",
             "downstream/factoryprobe/main.go", *("downstream/" + name for name in sources),
             "budget-negative.log", "ledger-negative.log", "baseline.log", "restored.log",
             "axioms.txt", "proof.ndjson", "con-ron.log"]
    return {**original, "revision": revision, "budget_vectors": budget, "authorization_vectors": auth,
            "mutations": {"budget": "budget_live", "ledger": "TestFactoryStore"},
            "store": "passed", "restored": True, "sha256": hashes(d, files)}
