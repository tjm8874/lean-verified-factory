#!/usr/bin/env python3
"""Agent & Skill Efficiency Evaluator (Layer 7 Eval Harness).

Parses an agent `transcript.jsonl` log and reports quantitative efficiency
metrics by model and overall:
  - Human intervention rate (USER_INPUT / PLANNER_RESPONSE)
  - Read-only turn ratio (detects excessive read_file loops)
  - Edit density ((edit_file + write_file) / PLANNER_RESPONSE)
  - Average / median LLM latency per turn vs tool execution time
  - Context compaction frequency & error rate
"""
from __future__ import annotations

import argparse
import json
import sys
from collections import defaultdict
from datetime import datetime
from pathlib import Path


def parse_ts(s: str | None) -> datetime | None:
    if not s:
        return None
    try:
        return datetime.fromisoformat(s.replace("Z", "+00:00"))
    except ValueError:
        return None


def analyze_transcript(path: Path) -> dict:
    events: list[tuple[datetime | None, str, str, int, list[str], str]] = []
    user_inputs = 0
    compactions = 0
    errors = 0

    with path.open("r", encoding="utf-8", errors="replace") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            try:
                obj = json.loads(line)
            except json.JSONDecodeError:
                continue
            t = str(obj.get("type") or "")
            ts = parse_ts(obj.get("created_at"))
            if t == "USER_INPUT":
                user_inputs += 1
            if "CHECKPOINT" in t or "COMPACT" in t:
                compactions += 1
            if obj.get("status") == "ERROR" or t == "ERROR_MESSAGE":
                errors += 1
            model = str(obj.get("model") or "unspecified")
            out_tok = int(obj.get("output_tokens") or 0)
            tcs = [
                str(tc.get("name", ""))
                for tc in (obj.get("tool_calls") or [])
                if isinstance(tc, dict)
            ]
            events.append((ts, t, model, out_tok, tcs, str(obj.get("status") or "")))

    by_model = defaultdict(lambda: {
        "turns": 0, "llm_sec": 0.0, "tool_sec": 0.0, "out_tok": 0,
        "read_only_turns": 0, "edit_calls": 0, "tool_calls": 0, "llm_durs": [],
    })

    last_model = "unspecified"
    total_turns = 0
    for i, (ts, t, model, out_tok, tcs, _st) in enumerate(events):
        next_ts = events[i + 1][0] if i + 1 < len(events) else None
        dt = (next_ts - ts).total_seconds() if (ts and next_ts) else 0.0
        if t == "PLANNER_RESPONSE":
            last_model = model
            total_turns += 1
            d = by_model[model]
            d["turns"] += 1
            d["out_tok"] += out_tok
            d["tool_calls"] += len(tcs)
            if tcs and all(x == "read_file" for x in tcs):
                d["read_only_turns"] += 1
            d["edit_calls"] += sum(1 for x in tcs if x in {"edit_file", "write_file"})
            if 0.0 <= dt < 600.0:
                d["llm_sec"] += dt
                d["llm_durs"].append(dt)
        else:
            if 0.0 <= dt < 3600.0:
                by_model[last_model]["tool_sec"] += dt

    models_summary: dict[str, dict] = {}
    for m, d in sorted(by_model.items()):
        if d["turns"] == 0:
            continue
        ld = sorted(d["llm_durs"])
        med_llm = ld[len(ld) // 2] if ld else 0.0
        avg_llm = d["llm_sec"] / len(ld) if ld else 0.0
        models_summary[m] = {
            "turns": d["turns"],
            "llm_hours": round(d["llm_sec"] / 3600.0, 2),
            "tool_hours": round(d["tool_sec"] / 3600.0, 2),
            "median_llm_sec": round(med_llm, 1),
            "avg_llm_sec": round(avg_llm, 1),
            "read_only_pct": round(100.0 * d["read_only_turns"] / d["turns"], 1),
            "edit_density": round(d["edit_calls"] / d["turns"], 3),
            "avg_tools_per_turn": round(d["tool_calls"] / d["turns"], 2),
        }

    return {
        "total_planner_turns": total_turns,
        "user_inputs": user_inputs,
        "human_intervention_pct": round(100.0 * user_inputs / total_turns, 2) if total_turns else 0.0,
        "turns_per_human_input": round(total_turns / user_inputs, 1) if user_inputs else None,
        "compactions": compactions,
        "errors": errors,
        "by_model": models_summary,
    }


def joint_study(path, plan_path, pin):
    """Validate the extra measurements without relaxing the paired trial protocol."""
    from repair_metrics import ARMS, analyze, valid_hash
    from requirement_data import decode, pinned_json, require

    plan = pinned_json(plan_path, pin)
    by_task = {t["id"]: t["joint_plan_sha256"] for t in plan["tasks"]}
    require(all(valid_hash(x) for x in by_task.values()), "invalid joint plan pin")
    counters = {arm: {"tokens": 0, "edits": 0} for arm in ARMS}
    events = []
    adherent = 0
    with path.open("rb") as stream:
        for line in stream:
            event = decode(line)
            if event["type"] == "REPAIR_ATTEMPT":
                arm = event["arm"]
                expected = by_task[event["task"]] if arm == "diagnosed" else None
                require(event.pop("joint_plan_sha256") == expected, "wrong treatment")
                for metric in ("tokens", "edits"):
                    value = event.pop(metric)
                    require(type(value) is int and value >= 0, "invalid measurement")
                    counters[arm][metric] += value
                ok = event.pop("plan_adherent")
                if arm == "diagnosed":
                    require(type(ok) is bool, "missing audit outcome")
                    adherent += int(ok)
                    require(ok or not event["passed"], "success despite plan drift")
                else:
                    require(ok is None, "control must not use the plan")
            events.append(event)
    result = analyze(plan, pin, events)
    for arm, row in result["arms"].items():
        row.update(counters[arm])
        row["edit_density"] = row["edits"] / row["turns"]
    planned = result["arms"]["diagnosed"]
    planned["plan_adherence"] = adherent / planned["turns"]
    result["turns_saved"] = result["arms"]["control"]["turns"] - planned["turns"]
    return result


def main() -> int:
    parser = argparse.ArgumentParser(description="Evaluate agent efficiency from transcript.jsonl.")
    parser.add_argument("transcript", help="Path to transcript.jsonl")
    parser.add_argument("--json", action="store_true", help="Emit JSON output")
    parser.add_argument("--repair-plan", type=Path, help="Use strict paired repair events")
    parser.add_argument("--repair-plan-sha256", help="Independent SHA-256 of the preregistered plan")
    parser.add_argument("--proof-outcomes", action="store_true", help="Audit PROOF_OUTCOME JSONL records")
    parser.add_argument("--joint-study", action="store_true", help="Measure planned and control repair trials")
    args = parser.parse_args()
    if args.proof_outcomes:
        from proof_routing import process_report
        from requirement_data import decode

        if args.repair_plan or args.repair_plan_sha256 or args.joint_study:
            parser.error("proof outcomes require a separate log")
        try:
            with Path(args.transcript).open("rb") as stream:
                result = process_report(decode(line) for line in stream)
        except (ValueError, KeyError, TypeError, OSError):
            parser.error("invalid proof outcome records")
        print(json.dumps(result, ensure_ascii=False, indent=2))
        return int(result["warning_count"] != 0)
    if args.joint_study and not args.repair_plan:
        parser.error("--joint-study requires --repair-plan")

    if args.repair_plan is not None or args.repair_plan_sha256 is not None:
        from repair_metrics import evaluate

        if not args.repair_plan or not args.repair_plan_sha256:
            parser.error("supply both the repair plan and its independently fixed SHA-256")
        try:
            grade = joint_study if args.joint_study else evaluate
            result = grade(Path(args.transcript), args.repair_plan, args.repair_plan_sha256)
        except (KeyError, OSError, TypeError, ValueError, RecursionError):
            print("Invalid, incomplete or unpinned repair study", file=sys.stderr)
            return 2
        if args.json:
            print(json.dumps(result, ensure_ascii=False, indent=2))
        else:
            print(result["status"], result["primary"])
            for arm, metrics in result["arms"].items():
                print(arm, json.dumps(metrics, sort_keys=True))
        return 0 if result["status"] == "PASS" else 1

    report = analyze_transcript(Path(args.transcript))
    if args.json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
    else:
        print(
            f"Turns={report['total_planner_turns']} | UserInputs={report['user_inputs']} "
            f"({report['human_intervention_pct']}%, {report['turns_per_human_input']} turns/input) | "
            f"Compactions={report['compactions']} | Errors={report['errors']}"
        )
        for m, s in report["by_model"].items():
            print(
                f"  [{m}] turns={s['turns']} avgLLM={s['avg_llm_sec']}s medLLM={s['median_llm_sec']}s "
                f"readOnly={s['read_only_pct']}% editDensity={s['edit_density']} tc/turn={s['avg_tools_per_turn']}"
            )
    return 0


if __name__ == "__main__":
    sys.exit(main())
