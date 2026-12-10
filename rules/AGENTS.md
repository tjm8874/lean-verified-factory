# Lean-Verified Auto-Improvement Rules

1. **Deterministic First, Prose Last**: Whenever a check can be enforced by a type system, linter, Lean 4 proof, differential test, or CI script, move it into code (`scripts/check_all_gates.sh`) and delete the redundant prose from skills/prompts.
2. **Immutable Core Protection**: Never modify protected axioms, golden tests, CI gates, or `CODEOWNERS` without an explicit `human-core-override` approval. Never weaken a gate to make a failing change pass.
3. **5 Machine Gates Required for Every Change**:
   - **Gate 1 (Formal)**: Lean 4 `lake build` with `0` errors, `0` `sorry`, and `0` unapproved axioms.
   - **Gate 2 (Static, Hygiene & Zero-Drift Docs/CI)**: Type/lint checks, binary/LOC bloat guard, 40-char SHA-pinned CI actions, source/AST-generated API reference `--check`, and zero leaked secrets/local paths/private hosts.
   - **Gate 3 (Differential / Golden)**: Bit-exact or tolerance-bounded parity against a trusted reference (e.g., reference vs optimized, `C=1` vs `C=N`, spec off vs spec on).
   - **Gate 4 (Statistical Perf — ABBA)**: Any performance claim must pass interleaved `A-B-B-A` (`N >= 3`) measurement without regression.
   - **Gate 5 (Red-Team, Real Red→Green & Zero-Drift Black-Box E2E)**: Multi-feature planted-fault QA, Real Red→Green bug-fix regression tests (must compile and fail on an **assertion** — never a build error — on the pre-fix commit, then pass post-fix), plus out-of-process compiled-binary E2E enforcing `100%` AST-verified operation/request-field/response-key coverage without touching core runtime code.
4. **Clean-Room & Permissive License Boundary**: External inspiration must come only from permissive licenses (MIT / Apache-2.0) or public papers; never copy code, never introduce noncommercial/copyleft/unlicensed-patent contamination, and always record attribution in `CREDITS.md`.
5. **Evaluate Skill/Rule Changes**: Treat prompt/rule/model changes as hypotheses; verify them with `scripts/eval_agent_efficiency.py` (turn count, edit density, compaction rate, gate pass rate).
6. **One-Turn Batched Read/Edit Discipline (No Serial I/O Loops)**:
   - **Never chain serial single-file `read_file` turns**: Read 2–6 related files via **parallel `read_file` in one turn**; for targeted spans across large or numerous files, locate lines with `git grep -n` and extract numbered slices in one shot (`python3 "$HOME/.gemini/config/plugins/lean-verified-factory/scripts/batch_io.py" slice fileA:10-40,90-120 fileB:1-30`).
   - **Never chain serial `edit_file` turns**: Use parallel `edit_file` (with `Edits` arrays for multi-hunk files) in one turn for 1–3 files or escape-heavy code; use atomic all-or-nothing `batch_io.py patch` (pre-validates all `count == 1` matches in memory before writing) for mechanical edits across 4+ files; delegate 20+ file changes to subagents.
7. **Single-Location Lean 4 SSOT IR (One-Way Multi-Target Codegen)**:
   - Domain state machines, closed enums, and cliff constants MUST have **exactly one source of truth in a single Lean 4 IR module** — never hand-duplicated across Lean string lists, Go/Rust/CUDA code, SQL `CHECK`/triggers, or annotation comments.
   - Generate typed Lean definitions, runtime code (`*_gen.go` / `generated_*.rs` / `*.cuh`), SQL enforcement triggers (`-- BEGIN LEAN-GENERATED SSOT`), and JSON contracts one-way from that Lean IR; enforce zero-drift regeneration and zero handwritten duplicates with `scripts/check_ssot_codegen.py` (Gate 2) and 3-way `Lean == Runtime == DB` differential parity (Gate 3).
