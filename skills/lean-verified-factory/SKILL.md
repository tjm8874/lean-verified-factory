---
name: lean-verified-factory
description: >-
  Deterministic autonomous software improvement workflow backed by Lean 4 formal
  proofs, Lean Native executable checks, immutable-core guards, differential parity tests, ABBA statistical
  benchmarking, and clean-room external scouting. Use when setting up or running
  high-autonomy, low-human-intervention engineering loops on any codebase.
---

# Lean-Verified Auto-Improvement Factory

Replace vague agent judgment with deterministic code gates. Keep agent discretion strictly to architecture, clean-room synthesis, and root-cause debugging.

For a Japanese request with an ambiguous threshold or exception, use [grill-human](../grill-human/SKILL.md). Agree on concrete examples before generating Lean. Use `scripts/lean_design.py` to recover the decision guide from trusted Lean definitions. The equality proof covers the supported decision function. Keep independent checks of the human interpretation and the deployed implementation.

## Lean Native

For a trusted Lean application, use [Lean Native](../../examples/lean-native/README.md) to ship the same rule that the theorem mentions. Keep the policy pure. Give its caller a direct reference and retain both names in compiler IR with `@[noinline]`. Review theorem statements, boundary cases and any vendored dependencies before running the build.

Run `python3 -B scripts/check_lean_native.py --project native --out "$(mktemp -d)/checked"` alongside the project's existing gates. Match the shipped file to the receipt's SHA-256. Report the named theorems, static IR paths, exact process probes and unverified IO separately. Keep existing parity checks for implementations in other languages.

## Architecture (7-Layer Stack)

| Layer | Responsibility | Deterministic Tool / Artifact |
| :--- | :--- | :--- |
| 1. Codebase Shape | Make illegal states unrepresentable; Single-Location Lean 4 SSOT IR | Type system + `scripts/check_ssot_codegen.py` (`templates/ssot_codegen.toml`) |
| 2. Static Analysis | Catch defects, leaks & enforce Lean coverage ratchet | `scripts/check_hygiene.py`, `scripts/check_immutable_core.py`, `scripts/measure_lean_coverage.py` |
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
2. **Single-Location Lean 4 SSOT IR**: Define FSMs, closed enums, and cliff constants in **one** Lean 4 IR module and emit Lean types, Go/Rust/CUDA code, SQL triggers, and JSON contracts one-way (`docs/IMPLEMENTATION_TO_LEAN_BRIDGE.md` §3). Enforce zero regen drift and zero handwritten duplicates via `scripts/check_ssot_codegen.py` (Gate 2) and 3-way `Lean == Runtime == DB` parity (Gate 3).
3. **Prove Then Implement**: Encode invariants (bounds, conservation laws, state-machine safety) in Lean 4; verify `0 sorry` and `0` unapproved axioms via `scripts/check_lean_axioms.py`.
4. **Differential & ABBA Verify**: Run `scripts/check_all_gates.sh`. For performance claims, run `scripts/abba_gate.py` (`N >= 3` interleaved `A-B-B-A`).
5. **Hygiene & Immutable Guard**: Confirm `check_hygiene.py` and `check_immutable_core.py` exit `0` before pushing or posting publicly.

### 3. Clean-Room Scouting & Independent Surprise QA
- **External Scout (Periodic)**: Scan MIT/Apache-2.0 repos and arXiv for transferable algorithms and failure modes ("他山の石" self-audits). Distill clean-room specs with 5 Machine Gates; cap Issues per run to prevent queue bloat.
- **Independent Surprise QA (Periodic)**: Trigger after `>= 5` releases with `0` open QA Issues. Combine untested 3-way feature matrices + non-standard inputs + cross-tier parity to catch silent regressions.

### 4. Evaluate Agent & Skill Changes
Run `python3 scripts/eval_agent_efficiency.py <transcript.jsonl>` after changing rules, skills, or models to verify that read-loop ratio, compaction rate, and turns-per-PR actually improved.

### 5. API Server & Control-Plane Zero-Drift Blueprint (Gate 2E + Gate 5B)
When the target codebase exposes an HTTP/SSE/RPC/MCP or CLI surface:
1. **100% Theorem-to-API Boundary Map (Gate 2C)**: Every cataloged Lean 4 theorem must be asserted by name in HTTP/API boundary tests covering exact threshold off-by-one points (e.g., `7499` vs `7500` bps) and closed-enum rejections.
2. **AST-Generated API Reference (`doc/*_API_Reference.md`, Gate 2E)**: Generate public API/MCP/CLI reference docs directly from the language AST (`go/ast`, Python `ast`, etc.) + OpenAPI spec; enforce byte-exact `--check` in CI.
3. **Out-of-Process Zero-Drift Black-Box E2E (Gate 5B, Zero Core LOC Impact)**:
   - Launch the real compiled static binary as a subprocess (real OS token permissions, CSP/DNS-rebinding/CSRF matrix, barrier-synchronized concurrency races, clean `SIGTERM` + DB `integrity_check`).
   - **Anti-Silent-Ignore Request Check**: Validate every outbound E2E test JSON key against the handler's live AST request struct so `encoding/json`-style decoders never silently ignore renamed fields.
   - **100% Positive Operation Lock**: Track `exercised_positive_ops == all_registered_ops` (HTTP routes, MCP tools, CLI subcommands) so adding an endpoint without a positive E2E case fails CI.
4. **Stateful Control-Plane Rework Prevention**: Enforce **Real Red→Green** bug-fix tests (pre-fix commit must compile and fail on an assertion, never a build error), behavioral wiring mutations (`guard_mutation_test.py` + `[[forbid_handwritten]]`), and `{cancel, retry, restart, migration}` lifecycle matrices; see `examples/leansonic-vs-leanrein-rework-analysis.md`.
5. **CI Supply-Chain & OS Containment Reference**: Before authoring GitHub Actions workflows, OS sandboxes (macOS Seatbelt SBPL / Linux `bubblewrap`), `git` subprocesses, or Go `netip` SSRF filters, consult [ci_and_sandbox_pitfalls.md](./references/ci_and_sandbox_pitfalls.md).
