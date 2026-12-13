"""Exercise real deletions and renames, separately from a human approval."""

import argparse
import json
import subprocess
import sys
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_requirement_trace import compare
from export_requirement_inventory import inventory
from requirement_data import read_json, require

TARGETS = {
    "Design.lean": "FactoryRules.canRetry",
    "ApprovalAcl.lean": "LeanRein.ApprovalAcl.high_risk_requires_fresh_biometric_challenge",
    "BudgetLedger.lean": "LeanRein.BudgetLedger.parallel_unsettled_blocks_overrun",
}


def scenario(repo, file, name, raw):
    def git(*args):
        return (
            subprocess.check_output(
                [
                    "git",
                    "-c",
                    "user.name=Test",
                    "-c",
                    "user.email=test@example.invalid",
                    "-c",
                    "commit.gpgsign=false",
                    "-c",
                    "core.hooksPath=/dev/null",
                    *args,
                ],
                cwd=repo,
                timeout=30,
            )
            .decode()
            .strip()
        )

    git("init", "-q")
    path = repo / "rules" / file
    path.parent.mkdir()
    scope = {
        "repository": "test/surface",
        "root": "rules",
        "modules": [file],
        "excluded": {},
    }

    def compile_revision(blob):
        path.write_bytes(blob)
        git("add", "rules")
        git("commit", "-qm", "surface test")
        return inventory(repo, git("rev-parse", "HEAD"), scope)

    def check(base, target, candidate):
        # Only the comparison step. No real document is proposed, signed or approved.
        record = {
            "inventory": base,
            "units": {"U01": {"role": "predicate", "links": [{"name": target}]}},
            "excluded_count": 0,
            "omitted_spans": 0,
        }
        return compare(record, candidate, candidate["commit"])

    base = compile_revision(raw)
    start, end = base["declarations"][name]["lines"]
    lines = raw.splitlines(keepends=True)
    renamed = name + "Revised"
    token = name.split(".")[-1].encode()
    require(raw.count(token) == 1, "expected a single leaf declaration")
    changes = {
        "deletion": b"".join(lines[: start - 1] + lines[end:]),
        "rename": raw.replace(token, token + b"Revised"),
    }
    for kind, blob in changes.items():
        inv = compile_revision(blob)
        result = check(base, name, inv)
        require(
            result["status"] == "FAIL"
            and result["units"]["U01"] == "missing"
            and result["missing_declarations"] >= 1,
            "missed " + kind,
        )
        if kind == "rename":
            require(
                renamed in inv["declarations"] and result["new_declarations"] >= 1,
                "missed new name",
            )
            require(
                check(inv, renamed, inv)["status"] == "PASS",
                "renamed baseline rejected",
            )
    restored = compile_revision(raw)
    require(
        check(base, name, restored)["status"] == "PASS", "restored revision rejected"
    )
    return {
        "target": name,
        "deletion": "detected",
        "rename": "detected",
        "restoration": "pass",
        "new_baseline": "pass",
    }


def replay(leanrein):
    pins = read_json(HERE.parent / "spec-delta/expectations.json")
    results = []
    for file, name in TARGETS.items():
        raw = (
            (HERE.parent / "lean-design/retry/Design.lean").read_bytes()
            if file == "Design.lean"
            else subprocess.check_output(
                [
                    "git",
                    "--no-replace-objects",
                    "show",
                    pins["leanrein"] + ":spec/LeanRein/" + file,
                ],
                cwd=leanrein,
                timeout=60,
            )
        )
        require(sha256(raw).hexdigest() == pins["sources"][file], "source changed")
        with TemporaryDirectory(prefix="scope-replay-") as tmp:
            results.append(scenario(Path(tmp), file, name, raw))
    return {
        "development_only": True,
        "human_approval": False,
        "leanrein": pins["leanrein"],
        "results": results,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("leanrein", type=Path)
    print(json.dumps(replay(parser.parse_args().leanrein), indent=2))
