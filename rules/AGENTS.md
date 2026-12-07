# Lean-Verified Auto-Improvement Rules

1. **Deterministic First, Prose Last**: Whenever a check can be enforced by a type system, linter, Lean 4 proof, differential test, or CI script, move it into code (`scripts/check_all_gates.sh`) and delete the redundant prose from skills/prompts.
2. **Immutable Core Protection**: Never modify protected axioms, golden tests, CI gates, or `CODEOWNERS` without an explicit `human-core-override` approval. Never weaken a gate to make a failing change pass.
3. **5 Machine Gates Required for Every Change**:
   - **Gate 1 (Formal)**: Lean 4 `lake build` with `0` errors, `0` `sorry`, and `0` unapproved axioms.
   - **Gate 2 (Static & Hygiene)**: Type/lint checks, binary bloat guard, and zero leaked secrets/local paths/private hosts.
   - **Gate 3 (Differential / Golden)**: Bit-exact or tolerance-bounded parity against a trusted reference (e.g., reference vs optimized, `C=1` vs `C=N`, spec off vs spec on).
   - **Gate 4 (Statistical Perf — ABBA)**: Any performance claim must pass interleaved `A-B-B-A` (`N >= 3`) measurement without regression.
   - **Gate 5 (Independent Red-Team QA)**: Periodically test untested multi-feature combinations and non-standard inputs to catch silent integration bugs.
4. **Clean-Room & Permissive License Boundary**: External inspiration must come only from permissive licenses (MIT / Apache-2.0) or public papers; never copy code, never introduce noncommercial/copyleft/unlicensed-patent contamination, and always record attribution in `CREDITS.md`.
5. **Evaluate Skill/Rule Changes**: Treat prompt/rule/model changes as hypotheses; verify them with `scripts/eval_agent_efficiency.py` (turn count, edit density, compaction rate, gate pass rate).
