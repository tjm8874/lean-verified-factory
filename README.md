<p align="center">
  <img src="assets/logo.svg" width="96" height="96" alt="Lean-Verified Auto-Improvement Factory logo" />
</p>

# Lean-Verified Auto-Improvement Factory

A general-purpose Antigravity plugin and deterministic verification toolkit for building **low-human-intervention, formally verified software improvement loops** — inspired by Lauren Tan's ("Poteto") 7-layer deterministic engineering principles and distilled from real-world production metrics in **[LeanSonic](https://github.com/tjm8874/LeanSonic)**.

[日本語 README](README.ja.md) · [LeanSonic Case Study](examples/leansonic-case-study.md) · [LeanSonic vs LeanRein Rework Analysis](examples/leansonic-vs-leanrein-rework-analysis.md) · [Go and Rust round-trip pilot](examples/roundtrip/README.md)

**[Roadmap](ROADMAP.md) · Continuous requirements engineering.** The planned workflow starts with research from LeanSonic and LeanRein, checks proposals against existing specifications and operational evidence, and records approved rules in Lean. The [v0.19.0 offline pilot](examples/continuous-requirements/README.md) traces a correction to affected decisions. Run `python3 examples/continuous-requirements/reproduce.py --out <new-directory>` to replay two examples. It leaves Lean sources unchanged. The guide and roadmap are in Japanese.

---

## Linux verification results

Follow the [Codex Cloud reproduction guide](repro/codex-cloud/README.md)
to rebuild #16–#20 from pinned sources. With network access, run
`python3 scripts/setup_codex_cloud.py --leanrein-gitlab` to obtain SQLite
and libc from their pinned upstream Git tags. Omit the flag if your Go
module proxy serves both downloads. Then run the following command offline.

```sh
python3 scripts/reproduce_codex_cloud.py --out "$(mktemp -d)/verification"
```

| Run | Verified scope |
| --- | --- |
| [#16](https://github.com/tjm8874/lean-verified-factory/issues/16#issuecomment-7645777766) | Go add and fits, Rust add |
| [#17](https://github.com/tjm8874/lean-verified-factory/issues/17#issuecomment-7645902058) | Separate add, fits and remaining proofs in both languages |
| [#18](https://github.com/tjm8874/lean-verified-factory/issues/18#issuecomment-7646045717) | Reservation predicates, composed Go step and 1,280 comparisons per language |
| [#19](https://github.com/tjm8874/lean-verified-factory/issues/19#issuecomment-7646115609) | LeanRein generated and downstream Go budget and authorization functions |
| [#20](examples/vram/README.md) | All ten V2 units, including the original and generated VRAM solvers, verified with the experimental Anneal checked_div extension. The unmodified pin verifies nine. 2,616 replay rows and 12 additional boundary cases |

## Core Philosophy: Deterministic Code First, Agent Judgment Last

Instead of relying on verbose prompts or vague "software factory" buzzwords, this plugin pushes every enforceable rule into **zero-token deterministic code** and reserves agent judgment strictly for architecture, clean-room synthesis, and debugging:

| Layer | Principle | Deterministic Mechanism in This Plugin |
| :--- | :--- | :--- |
| **1. Codebase Shape** | Make illegal states unrepresentable; Single-Location Lean 4 SSOT IR | `scripts/check_ssot_codegen.py` (Lean IR → Lean/Go/Rust/SQL zero-drift), `SKILL.md` |
| **2. Static Analysis** | Catch defects, leaks & measure Lean coverage | `scripts/check_hygiene.py`, `scripts/check_immutable_core.py`, `scripts/measure_lean_coverage.py` (constants / functions / decisions & loops across Go, Rust, CUDA, SQL) |
| **3. Testing** | Differential parity, golden tests, red-team surprise QA | Reference-vs-optimized parity & untested 3-way combo QA |
| **4. Formal Methods** | Prove invariants over *all* inputs (Lean 4) | `scripts/check_lean_axioms.py` (`0 sorry`, `0` unapproved axioms) + `lake build` |
| **5. Runtime** | Statistical proof & deterministic GPU bottleneck ranking | `scripts/abba_gate.py`, `scripts/cuda_next.py` (`cuda-perf-loop`) |
| **6. Feedback Loop** | Single-command CI gate + clean-room scouting | `scripts/check_all_gates.sh` (5 Machine Gates) |
| **7. Agent Judgment** | Minimal rules/skills, rigorously evaluated | `rules/AGENTS.md`, `batched-code-io` (`scripts/batch_io.py`), `scripts/eval_agent_efficiency.py` |

---

## Proof It Works: LeanSonic Real-World Autonomy Metrics

In **`tjm8874/LeanSonic`** (`v0.1.0` → `v2.19.0`, 11 calendar days from `2026-11-26` to `2026-12-07`), this architecture enabled near-zero human micromanagement without sacrificing formal correctness:

- **91 production releases** shipped in **11 days**
- **0.93% human intervention rate**: only **183 human messages** across **19,678 agent reasoning turns** (**107.5 autonomous turns per human input**, ~2.0 human touches per release)
- **96% autonomous merge rate on core guardrails**: only **4 of the latest 100 merged PRs** required `human-core-override` to touch immutable axioms/CI/goldens
- **79% autonomously sourced backlog**: **79 of the latest 100 closed Issues** were distilled clean-room via periodic MIT/Apache-2.0 & arXiv scouting with explicit 5 Machine Gates

See [examples/leansonic-case-study.md](examples/leansonic-case-study.md) for the full breakdown, including how `eval_agent_efficiency.py` caught a real model-switch regression (`read_file` loop doubling & edit density halving) from transcript data.

---

## Quick Start

### Install as an Antigravity Plugin
Copy or symlink this directory into `~/.gemini/config/plugins/lean-verified-factory/`, then enable it on the Customizations page.

### Turn a request into a checked design guide

Use [`$grill-human`](skills/grill-human/SKILL.md) to clarify a decision in Japanese. Review the boundaries, exceptions and expected outcomes with the person who made the request. Factory compiles the agreed rules to Lean, reads the typed definitions back, and generates a [Mermaid design guide](examples/lean-design/retry/guide.md). Lean checks that the expression recovered from the printed rules agrees with the original function on every input. The original intent and the meaning of inputs still need human review.

```sh
python3 -B scripts/lean_design.py demo --out retry-guide
python3 -B scripts/lean_design.py check retry-guide
```

The demo uses a fictional interview, Python 3.12+ and Lean 4.36.0 via elan. The [walkthrough in Japanese](examples/lean-design/README.md) covers revisions, supported decisions, and the optional offline HTML viewer.

### Compile a proved rule into a Lean executable

[Lean Native](examples/lean-native/README.md) builds a fresh Lake target, checks that the theorem names the rule and traces the compiled calls from `main` to that same definition. It then runs the binary and records each result and the binary's SHA-256. [LeanRein v2](https://github.com/tjm8874/LeanRein) is the first integration target.

```sh
out="$(mktemp -d)/checked"
python3 -B scripts/check_lean_native.py --project examples/lean-native --out "$out"
"$out/bin/quota" 7 3 10
```

This prints `allow`. With a request of 4 it prints `deny`. The proof covers the named policy. The compiler, IO, and behavior outside the recorded probes still need separate review.

### Check Lean → Go → Lean

Use Python 3.12+, Go 1.24+ and elan. The [round-trip guide (Japanese)](docs/GO_ROUNDTRIP.md)
also covers replay against a trusted LeanRein checkout with 64-bit Go 1.27.5.

```sh
elan toolchain install leanprover/lean4:v4.36.0
python3 -B scripts/setup_go_roundtrip.py
work=$(mktemp -d)
python3 -B scripts/check_go_roundtrip.py --out "$work/core"
```

This generates Go twice, extracts the generated functions with Go2Lean v0.5.0,
checks 16 named theorems with Lean and con-ron, and compares the compiled Go
programs with 1,361 Lean vectors and four retry steps. Five mutants must fail
both proof and execution checks. To include LeanRein, add `--repo ../LeanRein`
to setup and verification, then add `--reference` to verification for the pinned
25-file comparison. Use a fresh output path each time. No Rust toolchain or GPU
is required.

For a LeanRein revision containing #162 and #167, use the same full commit SHA
for setup and replay. This also regenerates two Go files and the SQLite triggers,
proves six policy functions against the source Lean IR, and compares another
1,130 decisions across Lean, compiled Go and SQLite.

```sh
LR=../LeanRein
rev=$(git -C "$LR" rev-parse HEAD)
python3 -B scripts/setup_go_roundtrip.py --repo "$LR" --revision "$rev"
python3 -B scripts/check_go_roundtrip.py --repo "$LR" --revision "$rev" --ssot --out "$(mktemp -d)/full"
```

### Trace a requirement to compiled Lean

The [private requirement ledger](docs/REQUIREMENT_TRACE.md) binds UTF-8 source spans and positive and negative examples to an independently exported Lean inventory. Run `python3 -B examples/requirement-trace/demo.py` for a fictional interview and temporary signatures. The result separates structural links from pending caller evidence and semantic review.

Run `python3 scripts/lean_design.py diff v1 v2 --allow-result true --out changes` to [compare permission sets](docs/SPEC_DELTA.md). The linked design guide distinguishes Lean-checked witnesses, proved inclusions, bounded agreement and unresolved cases. A pinned ledger reference and the previous version have separate results.

The [report-only review protocol](docs/REQUIREMENT_REVIEW.md) seals a Lean-only reading and a separate comparison with the source request before revealing machine results. Run `python3 -B examples/requirement-review/demo.py` for a scripted demonstration with temporary keys and one abstention.

### Count human audit lines

[Gate 2 audit accounting](docs/AUDIT_LOC.md) checks regenerated bytes and a separately pinned verification manifest before applying total and per-file limits. The report distinguishes human review, formally proved ranges and tested SQL triggers. Unproved generated code stays in the human budget. See the [review policy](docs/IMPLEMENTATION_TO_LEAN_BRIDGE.md#verified-generated-code-and-human-audit-limits).

### Run the 5 Machine Gates in Any Repository
```bash
LEAN_SPEC_DIR=spec \
STATIC_CMD="cargo clippy -- -D warnings" \
DIFF_TEST_CMD="cargo test --release" \
./scripts/check_all_gates.sh
```

Set `LEAN_ENV_SPEC_AUDIT=1` to inspect compiled theorem types and proof terms after a successful Lake build. Unused Prop binders fail the check. Put `-- allow-unused-hyp: reason` immediately above a theorem to record a reviewed exception. Contradiction eliminators are reported for review. The audit uses one Lean process and scales with term size. Keep source mutation for semantic checks.

For a trusted Lake project, run `python3 scripts/check_theorem_locks.py spec --locks theorem_locks.json --proof-deps --json`. The report separates specification dependencies, direct proof edges and transitive theorem, axiom and opaque dependencies. Impact counts distinct downstream locks. Imported constants stop the traversal and contribute their kernel axioms. Opaque bodies remain hidden. Proof changes leave statement and definition hashes independent of this report.
 Use `python3 scripts/check_lean_spec_faithfulness.py spec --env-check --json` for per-module declaration and theorem counts, including modules without theorems.

Generating and verifying theorem locks requires Lean 4.36.0. The parser reads the full binder and type syntax, including `:=` in defaults and `let` expressions. Proof-only edits pass. Unsupported syntax stops verification. If an old lock was truncated, regenerate it on the original approved revision and review the difference. Check changes to referenced definitions and section variables separately.

SQL coverage recognizes paired, standalone generator comments. Marker text in prose, strings or block comments grants no credit. Use `generated_globs` to declare wholly generated SQL files.

Set `LEAN_SPEC_MUTATION=1` to test explicit guard binders one deletion at a time. To restrict the scope, generate a lock file on the approved revision with `python3 scripts/check_theorem_locks.py spec --generate --locks theorem_locks.json` and supply it as `THEOREM_LOCKS_FILE` on the candidate. Do not regenerate the baseline during verification. A surviving proof is reported as `SURVIVED`. A selection without supported binders is `NOT_APPLICABLE`. A failed proof after deletion does not establish semantic fidelity.

[Proof diagnostics](examples/proof-diagnostics/README.md) require a pinned receipt from `scripts/capture_build.py` and its matching `lake build` log and report failures, typed local hypotheses and the smallest supported proof range in JSON and Markdown. `python3 scripts/diagnose_proofs.py --help` lists the inputs. An independently pinned #31 witness can flag a changed boundary even after a successful build. The command never edits the project.

### Evaluate Your Own Agent / Skill Changes
```bash
python3 scripts/eval_agent_efficiency.py path/to/transcript.jsonl
```

### Measure Lean 4 Verification Coverage (Constants / Functions / Decisions & Loops)
```bash
python3 scripts/measure_lean_coverage.py . --markdown
# Optional Gate 2 thresholds & ratchet:
python3 scripts/measure_lean_coverage.py . --config templates/lean_coverage.toml --baseline coverage_baseline.json --ratchet
```

### Run Self-Tests
```bash
python3 -m unittest discover -s tests -v
```

### Check candidate rules and implementations

- Before Gate 1, set `SPEC_CLARIFICATION_DIR=examples/spec-clarification` to [compare candidate rules](examples/spec-clarification/README.md). Missing or stale decisions stop the build.
- At Gate 2, inspect the [call graph and trust ledger](docs/TRUST_LEDGER.md). Set `LEAN_COVERAGE_BASELINE` with `LEAN_COVERAGE_CONFIG` to check for regressions.
- Set `SPEC_GRADING_LEDGER=examples/spec-grading/cases.json` to [audit past grading decisions](examples/spec-grading/README.md). Add `SPEC_GRADING_CLARIFICATION_DIR=examples/spec-clarification` to replay trusted Lean inputs. A successful audit checks the records. A reviewer still decides whether to change the reference.
- To [check requirements against compiled Lean clauses](docs/CYCLE_CONSISTENCY.md), set `CYCLE_REQUIREMENTS` to a reviewed requirements file, `CYCLE_REQUIREMENTS_SHA256` to its independently pinned digest and `CLAUSE_INVENTORY` to a fresh output path. Use the matching `LEAN_SPEC_DIR`.
- At Gate 3, set `TRANSFER_AUDIT_RECEIPT=transfer.json` to [compare the compiled Lean and Go examples](docs/TRANSFER_AUDIT.md) and check that the audit catches changes on either side.

### Reviewing changes to Lean specifications

- [Joint plans](docs/JOINT_PLAN.md) connect API obligations to compiled proofs and compare the premises they use. Set `JOINT_PLAN`, `JOINT_PLAN_SHA256` and `JOINT_PLAN_REPORT` together for Gate 2.
- [Theorem review](docs/THEOREM_REVIEW.md) tracks dependencies and proof cost. Supply `THEOREM_REVIEW_FILE` and its trusted `THEOREM_REVIEW_SHA256` together. Keep both digests outside the candidate checkout.
- Run `python3 scripts/check_quota_reuse.py` to check the public quota example against three equivalent implementations and a counterexample with fixed proofs.
