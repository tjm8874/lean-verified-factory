# Implementation-to-Lean 4 Refinement Bridge Guide

Real-world formal verification failures in production codebases (`LeanSonic`, `LeanRein`) overwhelmingly stem from **specification-implementation drift** rather than broken proofs. This guide summarizes the 6 recurring drift patterns and how to close them mechanically.

---

## 1. The 6 Recurring Drift Patterns (P1–P6)

| Pattern | Failure Mode | Deterministic Countermeasure |
| :--- | :--- | :--- |
| **P1. Type / Semantics Mismatch** | Closed Lean `enum` vs runtime `String`, unbounded `Nat` vs fixed-width saturating `usize`/`u64`, left-fold vs right-fold | Lower types mechanically from implementation; explicitly model unknown values, saturation/overflow, and fold order |
| **P2. Disconnected Proof Target** | Proof checks a shadow constant instead of the catalog/runtime value, or `@[implemented_by]` splits runtime codegen from kernel definition | Ban `@[implemented_by]` / `@[extern]` in Gate 1; bind generated tables/constants via kernel `by decide` checks |
| **P3. Weak Predicate Passing Illegal Inputs** | Missing upper bounds (e.g., `threads <= 1024`), zero-byte footprint admitted, or empty `HEAD..HEAD` git diff | Add negative/counterexample theorems AND run **Guard Mutation Tests** (`scripts/guard_mutation_test.py`) |
| **P4. Silent Trust-Base Expansion** | Partial axiom audit misses `bv_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler`; single-kernel trust | Run whole-environment `collectAxioms` (`check_lean_axioms.py --env-check`) allowing ONLY `propext`, `Quot.sound`, `Classical.choice` + optional `leanchecker` / `con-ron` (`check_lean_independent.py`) |
| **P5. Claim / Doc Drift** | README theorem counts or coverage claims diverge from actual compiled spec | Generate counts and claims exclusively from `receipt.v1.json` + lock signatures with `theorem_locks.json` |
| **P6. Incomplete Fixes / Bypass Paths** | A secondary API/SQLite path bypasses the checked guard | Pair every fix with a guard mutation test and explicit `assumed` / `unproven` accounting in `receipt.v1.json` |

---

## 2. Mechanical Lowering Bridges (Clean-Room, Permissive Licenses)

Instead of hand-translating critical runtime logic into Lean 4 (which invites P1/P2 drift), lower the implementation directly to Lean 4 and prove **refinement** against your high-level specification:

### Rust -> Lean 4
- **Google Anneal** captures compiler MIR and checks a Lean theorem for an explicit scope, specification, target and compiler profile. Its alpha receipts require review of the assumptions and deferred obligations. A selected function does not cover its callers or CUDA/FFI.
- **Aeneas** provides a separate functional translation route. Keep evidence for each tool and scope distinct.
- The [round-trip pilot](../examples/roundtrip/README.md) shares Lean rules between Go and Rust, checks the extracted Go functions and has an opt-in Linux Anneal probe. Local Rust differential tests confer no MIR proof status.

### Go -> Lean 4
- **`kitproj/go2lean`** (MIT):
  - Translates deterministic Go decision/scoring functions (e.g., risk scorers, taint classifiers, budget ledgers) into Lean 4, preserving string/unknown-value handling and fail-closed branches.
  - Pair with `by decide` exhaustive checks over finite domains and guard-mutation tests over the Go entry points.

### Kernel-Checked Code Generation
- Whenever Lean 4 generates C/CUDA/Rust/Go headers or lookup tables, **never trust runtime-only `@[implemented_by]` codegen** without kernel verification.
- Emit a companion Lean check module whose generated values are verified by the Lean kernel (`by decide` / `rfl`) against the proved specification, and verify all statements with `scripts/check_theorem_locks.py`.

---

## 3. Single-Location Lean 4 SSOT IR -> Multi-Target Codegen (Lean / Go / Rust / SQL)

Distilled from `LeanRein#116` / `v1.8.0`: **never duplicate state machines, closed enums, or cliff constants** across Lean `inductive` types, Lean string lists, Go/Rust guards, SQL `CHECK` constraints/triggers, or annotation comments (such as `//lean:ensures`). **SSOT must always live in exactly one Lean 4 IR module.**

### Architecture

```text
           spec/<Project>/SSOTIr.lean   (THE ONLY SSOT)
    (StateMachine transitions, EnumDomain, CliffConstants)
                             │
           `lake exe <gen> emit` (one-way, idempotent)
     ┌───────────────┬───────┴────────┬──────────────────┐
     ▼               ▼                ▼                  ▼
  Lean Types     Runtime Code     SQL DDL / Triggers   JSON Contracts
 (Gen/*.lean)  (*_gen.go / .rs)  (-- BEGIN GENERATED)  (oracle/enum)
     │               │                │                  │
     └───────┬───────┴────────────────┴──────────────────┘
             ▼
  Closed-Loop Verification (Gates 1–3):
  • Gate 1: Prove IR invariants (wf, terminal absorption, reachability,
            frozen-state step bans, round-trip) via `by decide` + lock statements.
            Lower generated runtime code back to Lean (`go2lean` / `anneal`) and
            prove refinement `impl = pure (IR.allows ...)`.
  • Gate 2: `scripts/check_ssot_codegen.py --manifest <ssot_codegen.toml>`
            enforces `git diff --exit-code` after regen, balanced generated
            regions, and ZERO handwritten duplicate literals outside the IR.
  • Gate 3: 3-way exhaustive differential matrix (`Lean oracle == Runtime == DB`)
            over every `(state, next_state)` cell + guard mutations (hand-editing
            generated Go/SQL/Lean, mutating IR, or adding an unmodeled SQL CHECK
            value must all fail RED).
```

### Mandatory Rules for Lean SSOT IR Adoption
1. **Exactly One Authoritative IR**: Define each FSM (`states`, `terminalStates`, `frozenStates`, `transitions`), closed enum (`EnumDomain`), and threshold constant in one `.lean` IR file (`ssot.lean_ir_root` in `templates/ssot_codegen.toml`).
2. **Enforce at the Database Boundary**: Generate `BEFORE INSERT` / `BEFORE UPDATE OF <col>` SQL triggers directly from the Lean IR into marked `-- BEGIN LEAN-GENERATED SSOT` .. `-- END LEAN-GENERATED SSOT` regions so illegal transitions (e.g., `completed -> running`) `ABORT` even on raw SQL paths.
3. **Eliminate Handwritten Duplicates**: Delete handwritten transition switches and raw status/enum string literals in runtime code; enforce zero regressions in Gate 2 via `scripts/check_ssot_codegen.py` (`[[forbid_handwritten]]`).
4. **Closed-Loop Refinement, Not Comment Specs**: Treat comments (`//lean:ensures`) only as extraction metadata, never as the specification source of truth. Prove the lowered runtime function refines the Lean IR directly.

### Verified generated code and human audit limits

Count every physical line against both the human audit budget and the per-file cap by default. A protected verification job may separate **only the exact source ranges that pass both checks**.

1. **Zero drift.** Regenerate deterministically from the approved Lean IR in isolation. Compare every byte of each generated Go or Rust file or complete SQL region, including delimiters, with the candidate **before** running any in-place generator. Use the repository's check mode or the equivalent isolated comparison alongside `check_ssot_codegen.py`. A filename, comment, marker or clean Git diff cannot establish this condition.
2. **Evidence for that range.** For Go or Rust, extract the regenerated code through Go2Lean or Anneal. Prove equality to the original Lean specification for **all inputs** in the declared model with the Lean kernel and replay the named theorem with `con-ron --verified`. Reject unapproved axioms, incomplete scopes, assumptions and deferred obligations. A result limited to captured MIR leaves source and deployed-binary correspondence open. For SQL, require Lean ↔ compiled runtime ↔ database parity and adversarial trigger tests against that exact schema. Record tested SQL separately from formally proved code.

A partly verified file keeps every uncovered line in the human budget. Count a registered emission with no proof claim entirely there. A stale inventory, failed claim, changed evidence, unregistered marker or ambiguous boundary fails the check without awarding any credit. Bind the inventory, emitted bytes, evidence and reviewed range-to-theorem or range-to-test mapping to a manifest digest supplied independently by the protected job. See the [Gate 2 instructions and LeanRein example](AUDIT_LOC.md).

**Three layers always remain under human review**

| Layer | What reviewers retain |
| --- | --- |
| Requirements and specification | Check the original requests, exceptions, units, boundary examples and `spec/**/*.lean` together. A correct implementation can still implement the wrong requirement. Follow [#31](https://github.com/tjm8874/lean-verified-factory/issues/31) for independent requirement checks. |
| Wiring and side effects | Review handwritten callers, adapters, transaction boundaries, failure paths and external effects. Pair AST checks of actual call sites with behavioral mutation tests and three-way execution comparisons. |
| Trusted computing base (TCB) | Pin the generator, Go2Lean, Anneal, Lean toolchain (`lean-toolchain`), con-ron, proof bridges, audit tools, approved scopes and CI jobs. Protect these inputs, `ci/` and `.github/workflows/` with Gate 0 and human review. Keep the trust anchor outside the candidate change. |

---

## 4. Preventing Rework & Regressions in Stateful Control Planes

LeanSonic's numerical paths can often compare exact outputs for a given workload. A stateful control plane needs observations across the HTTP handler, runtime loop, persisted state and external effect. LeanRein's cancellation and stall-threshold issues show which observations were missing. [Issue comparison and release evidence](../examples/leansonic-vs-leanrein-rework-analysis.md)

1. **Generate From Lean, Don't Describe After the Fact**: Duplicating states/enums/cliffs across Go, SQL `CHECK`, and Lean invites recurring drift; generate all targets one-way from one Lean IR module (`scripts/check_ssot_codegen.py`).
2. **Behavioral Wiring > Presence-Only Checks**: Never treat "symbol appears in file" as proof of wiring; combine `[[forbid_handwritten]]` duplicate scanning with `scripts/guard_mutation_test.py` and set `expected_failure_line` to the exact assertion diagnostic from a live runtime probe. The runner requires a passing baseline. Catalog entries without the diagnostic retain exit-code-only mutation detection.
3. **Real Red→Green Issue Regression Gate**: A bug-fix regression test MUST compile and execute on the pre-fix commit and fail on an **assertion** (never count a compile/build error as reproduction), then pass on the fix commit.
4. **Lifecycle & Cancellation Matrix**: Exercise every stateful/external-effect path under `{normal, mid-flight cancel, retry/timeout, process restart, golden-DB migration}` so point fixes do not break adjacent lifecycle transitions.
