"""Bounded replay for trusted, self-contained single-module proof submissions."""

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from check_lean_axioms import ENV_AUDIT_LEAN_TEMPLATE, audit_lean_dir
from check_theorem_locks import _entries, parse_theorems, statement_sha256
from proof_routing import exhausted
from requirement_data import decode, digest, encoded, require, write_new

INVENTORY = """
open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `MODULE | throwError "missing module"
  for n in env.header.moduleData[idx.toNat]!.constNames do
    if let some (.thmInfo _) := env.find? n then
      IO.println ("PROVED " ++ n.toString)
"""


def verify(root, locks, beats, seconds, candidates):
    require(beats > 0 and seconds > 0, "positive limits required")
    entries = _entries(decode(locks))
    require(all("closure_sha256" not in row for row in entries), "need statement-only v1 locks")
    rows = {e["theorem"]: dict(statement=e["statement_sha256"], complete=False,
                                sound=False, termination="unchecked") for e in entries}
    result = dict(locks_sha256=digest(locks), max_heartbeats=beats, wall_seconds=seconds,
                  obligations=rows, status="FAIL", candidates={}, trivial={})
    try:
        modules = [p for p in root.rglob("*.lean") if ".lake" not in p.parts]
        require(len(modules) == 1 and modules[0].parent == root, "expected one root module")
        file = modules[0]
        module = file.stem
        require(re.fullmatch("[A-Za-z][A-Za-z0-9_]*", module), "invalid module name")
        raw = file.read_bytes()
        result["source_sha256"] = digest(raw)
        source = raw.decode()
        require("maxHeartbeats" not in source, "local heartbeat override")
        decls = parse_theorems({file.name: source})[file.name]
        by_name = {d["name"]: d for d in decls}
        require(len(decls) == len(rows) and by_name.keys() == rows.keys(), "incomplete inventory")
        for e in entries:
            d = by_name[e["theorem"]]
            require(e.get("file", file.name) == file.name and
                    e["statement_sha256"] == statement_sha256(d["signature"]), "statement drift")
        require(set(candidates) <= rows.keys(), "unknown candidate")
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            (work / file.name).write_bytes(raw)
            require(audit_lean_dir(work, set())["status"] == "PASS", "source integrity")
            deadline = time.monotonic() + seconds

            def run(cmd, data=None, trial=False):
                proc = subprocess.run(cmd, cwd=work, env=dict(os.environ, LEAN_PATH=tmp),
                                      input=data, text=True, capture_output=True,
                                      timeout=max(0, deadline - time.monotonic()))
                if proc.returncode:
                    log = proc.stdout + proc.stderr
                    if exhausted(log):
                        raise TimeoutError(log[-500:])
                    if trial and proc.returncode == 1 and "error:" in log:
                        return None
                    raise ValueError(log[-500:] or "checker failed")
                return proc.stdout

            lean = ["lean", f"-DmaxHeartbeats={beats}"]
            run([*lean, "-o", module + ".olean", file.name])
            run(["leanchecker", module])
            script = ENV_AUDIT_LEAN_TEMPLATE.format(imports="import " + module,
                                                     module_names="`" + module)
            log = run(["lean", "--stdin"], script + INVENTORY.replace("MODULE", module))
            require("ENV_AXIOM_AUDIT_PASS:" in log, "axiom audit missing")
            proved = [line[7:] for line in log.splitlines() if line.startswith("PROVED ")]
            for name, row in rows.items():
                hits = [n for n in proved if n == name or n.endswith("." + name)]
                require(len(hits) == 1, "missing or ambiguous kernel theorem: " + name)
                row.update(complete=True, sound=True, termination="finished", declaration=hits[0])
            # Replay in the original prefix. The candidate and later lemmas
            # cannot be used to solve themselves, even via a simp attribute.
            for name in candidates:
                start = by_name[name]["proof_start"]
                require(raw[start:].startswith(b":="), "unsupported candidate")
                for tactic in ("rfl", "simp"):
                    prefix = raw[:start].decode() + ":= by " + tactic + "\n"
                    if run([*lean, "--stdin"], prefix, trial=True) is not None:
                        result["trivial"][name] = tactic
                        break
                else:
                    result["candidates"][name] = rows[name]["statement"]
        result["status"] = "PASS"
    except (TimeoutError, subprocess.TimeoutExpired):
        result["failure"] = "non_terminating"
        for row in rows.values():
            if row["termination"] == "unchecked":
                row["termination"] = "budget_exceeded"
    except (ValueError, OSError) as exc:
        result["failure"] = str(exc)
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("root", type=Path)
    parser.add_argument("--locks", required=True, type=Path)
    parser.add_argument("--receipt", required=True, type=Path)
    parser.add_argument("--heartbeats", type=int, default=200000)
    parser.add_argument("--seconds", type=int, default=60)
    parser.add_argument("--candidate", action="append", default=[])
    args = parser.parse_args()
    result = verify(args.root, args.locks.read_bytes(), args.heartbeats, args.seconds, args.candidate)
    write_new(args.receipt, encoded(result))
    print(json.dumps(result))
    return int(result["status"] != "PASS")


if __name__ == "__main__":
    sys.exit(main())
