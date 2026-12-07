---
name: lean-verified-factory
description: >-
  Deterministic autonomous software improvement workflow backed by Lean 4 formal
  proofs, immutable-core guards, differential parity tests, ABBA statistical
  benchmarking, and clean-room external scouting. Use when setting up or running
  high-autonomy, low-human-intervention engineering loops on any codebase.
---

# Lean-Verified Auto-Improvement Factory

Replace vague agent judgment with deterministic code gates. Keep agent discretion strictly to architecture, clean-room synthesis, and root-cause debugging.

## Architecture (7-Layer Stack)

| Layer | Responsibility | Deterministic Tool / Artifact |
| :--- | :--- | :--- |
| 1. Codebase Shape | Make illegal states unrepresentable; SSOT catalogs; prune dead code | Type system + module boundaries |
| 2. Static Analysis | Catch defects & leaks before execution | `scripts/check_hygiene.py`, `scripts/check_immutable_core.py`, linters |
| 3. Testing | Differential parity, golden tests, red-team surprise QA | Reference vs optimized parity suites |
| 4. Formal Methods | Prove invariants over all inputs (Lean 4) | `scripts/check_lean_axioms.py` + `lake build` |
| 5. Runtime | Assertions, sanitizers, interleaved ABBA perf verification | `scripts/abba_gate.py` |
| 6. Feedback Loop | One-command 5-Gate CI + clean-room external scouting | `scripts/check_all_gates.sh` |
| 7. Agent Judgment | Minimal skill/rule surface + quantitative eval harness | `scripts/eval_agent_efficiency.py` |

## Workflow

### 1. Bootstrap a Repository
1. Copy `scripts/` into the target repo's `tools/` (or `ci/`) directory.
2. Define `IMMUTABLE_PATHS` (e.g., `spec/**/Axioms.lean`, `ci/`, `tests/goldens/`, `CODEOWNERS`) in `check_immutable_core.py` or via `IMMUTABLE_CORE_CONFIG`.
3. Wire `scripts/check_all_gates.sh` into CI and make it the single entry point agents run before opening a PR.
4. Define a **Hard Scope Lock** (target platforms, supported workloads, license boundary: MIT/Apache-2.0 only) so autonomous scouting never creates off-scope noise.

### 2. Autonomous Improvement Loop (Per Issue / PR)
1. **Contract First**: Every Issue must state explicit **5 Machine Gates** acceptance criteria before coding starts.
2. **Prove Then Implement**: Encode invariants (bounds, conservation laws, state-machine safety) in Lean 4; verify `0 sorry` and `0` unapproved axioms via `scripts/check_lean_axioms.py`.
3. **Differential & ABBA Verify**: Run `scripts/check_all_gates.sh`. For performance claims, run `scripts/abba_gate.py` (`N >= 3` interleaved `A-B-B-A`).
4. **Hygiene & Immutable Guard**: Confirm `check_hygiene.py` and `check_immutable_core.py` exit `0` before pushing or posting publicly.

### 3. Clean-Room Scouting & Independent Surprise QA
- **External Scout (Periodic)**: Scan MIT/Apache-2.0 repos and arXiv for transferable algorithms and failure modes ("他山の石" self-audits). Distill clean-room specs with 5 Machine Gates; cap Issues per run to prevent queue bloat.
- **Independent Surprise QA (Periodic)**: Trigger after `>= 5` releases with `0` open QA Issues. Combine untested 3-way feature matrices + non-standard inputs + cross-tier parity to catch silent regressions.

### 4. Evaluate Agent & Skill Changes
Run `python3 scripts/eval_agent_efficiency.py <transcript.jsonl>` after changing rules, skills, or models to verify that read-loop ratio, compaction rate, and turns-per-PR actually improved.
