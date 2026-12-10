# Empirical Analysis: Why Rework & Regressions Stay Low in LeanSonic vs. High in LeanRein (v1.0–v1.7)

Both **[`tjm8874/LeanSonic`](https://github.com/tjm8874/LeanSonic)** (Blackwell Rust/CUDA inference engine) and **[`tjm8874/LeanRein`](https://github.com/tjm8874/LeanRein)** (Go/SQLite multi-agent governance & budget control plane) were built with Lean 4 formal verification and the 5-Machine-Gate workflow.

Yet their rework and regression profiles diverged sharply until `LeanRein v1.8.0`:
- **`LeanSonic`**: High first-pass merge durability; issues are predominantly forward-looking performance/capability additions (`79%` autonomous scouting) with rare follow-up regressions.
- **`LeanRein` (`v1.0`–`v1.7`)**: Repeated multi-release rework chains (e.g., FSM/status bugs `#36 → #63 → #70 → #82 → #85 → #97 → #100 → #116`, `target_kind` omissions `#59 → #78 → #95 → #110 → #118`, taint-washing `#60 → #79 → #112`, cliff-constant drift `#72 → #117 → #123`, and incomplete-fix regressions `#97 → #111 → #124`, `#110 → #122`, `#107 → #121/#125`).

This document distills the **6 structural root causes** behind that gap and maps each one to a deterministic countermeasure in `lean-verified-factory`.

---

## 1. Side-by-Side Root Cause Matrix

| Dimension | LeanSonic (Low Rework / Regression) | LeanRein v1.0–v1.7 (High Rework / Regression) | Deterministic Countermeasure in This Factory |
| :--- | :--- | :--- | :--- |
| **1. Direction of Truth** | **Generative (`Lean → Code`)**: `lake exe leansonic-gen` emits 9 Rust/CUDA/Lean/Doc artifacts one-way (`git diff --exit-code`). | **Post-hoc / Duplicated (`Code ↔ Lean`)**: State strings, enums, and cliff constants hand-copied across Go, SQL `CHECK`, Lean lists, and `//lean:ensures` comments. | **Single-Location Lean 4 SSOT IR** (`scripts/check_ssot_codegen.py`, `templates/ssot_codegen.toml`, `docs/IMPLEMENTATION_TO_LEAN_BRIDGE.md` §3). |
| **2. Oracle Strength** | **Universal `0-ULP` mathematical oracle**: `tokens → logits` (`Solo == DFlash2 == C=64 == Spilled`). Any bug anywhere breaks bit-exact parity. | **Stateful multi-layer control plane**: HTTP × Go goroutines × SQLite × external I/O has no single scalar oracle; secondary SQL `UPDATE` paths silently bypass handler guards. | **DB-boundary enforcement** (Lean-generated `BEFORE INSERT/UPDATE` SQL triggers) + **3-way exhaustive matrix diff** (`Lean == Runtime == DB`). |
| **3. Wiring Verification** | Generated Rust/CUDA constants are compiled directly into kernels (`clippy -D warnings`, `EmitKernel.lean`). | **Presence-only wiring check**: Gate 2F only checked whether `policy.X` appeared *somewhere* (even in comments), missing hardcoded duplicates (`7500`, `52/50`) and dead wiring (`StallHaltSteps`, `#117/#123`). | **Forbid handwritten duplicates** (`[[forbid_handwritten]]`) + **behavioral guard mutation** (`scripts/guard_mutation_test.py`: mutating a constant must flip a live test). |
| **4. Regression Test Validity** | Real hardware `ABBA` + `0-ULP` + `compute-sanitizer` on every PR. | **Tautological / compile-fail-masked Red→Green**: Pre-fix build errors were counted as "Red (reproduced)" (`#114/#125`), letting non-reproducing tests pass and hide incomplete fixes. | **Real Red→Green Issue Gate**: Pre-fix commit MUST compile and execute the regression test and fail on an **assertion** (never a build error), then pass post-fix. |
| **5. Side-Effect Blast Radius** | Explicit cross-model non-interference proofs (`ChangeImpactAndNonInterference.lean`) + periodic 3-way `Surprise QA`. | **Point-fix tunnel vision**: Fixing one bug broke adjacent async/cancel paths (`#110 → #122` mid-dispatch cancel overwrote sent effect; `#111 → #124` non-chain cancel refunded reservation). | **Lifecycle & Cancellation Matrix**: Test every external-effect / stateful path under mid-flight `cancel`, `retry`, `SIGTERM`/restart, and golden-DB migration. |
| **6. Trust-Boundary Grounding** | Hardware/OS boundaries isolated (`O_DIRECT` alignment, `SM120` carveout) and explicitly listed under `assumed`. | **Self-asserted client inputs**: Client-supplied `device_kind` at pairing bypassed hardware biometric assurance (`#121`). | Bind formal security tiers to **unforgeable cryptographic/OS evidence** (attestation/AAGUID); record unverified boundaries in `receipt.v1.json` (`assumed`). |

---

## 2. Key Takeaway: Why "Generate From Lean" Beats "Verify Against Lean"

When Lean 4 is used **after the fact** to describe handwritten Go/Rust/SQL code:
1. Every domain change requires synchronized edits in **3–5 locations** (Lean types, Lean string lists, runtime switch/if logic, SQL `CHECK`/triggers, docs/tests).
2. Agents reliably update 2 or 3 of those locations and miss 1 — creating **structural drift** that passes narrow unit tests and reappears 1–2 releases later as a regression.
3. Fixing the regression with another point patch without unifying the source of truth often introduces a **second-order side effect** on an adjacent state transition.

When **exactly one Lean 4 IR module is the generator** (`LeanSonic` from v0.x; `LeanRein` from `v1.8.0` / `#116`):
1. A state, enum value, or threshold exists in **one file**.
2. `lake exe <gen>` regenerates typed Lean definitions, runtime constants/guards, SQL enforcement triggers, and JSON oracle tables deterministically.
3. Gate 1 (`lake build` + `by decide` + `leanchecker`), Gate 2 (`check_ssot_codegen.py`: zero regen diff + zero handwritten duplicates), and Gate 3 (3-way `Lean == Runtime == DB` matrix diff + guard mutation) make partial updates **unrepresentable in CI**.

---

## 3. Practical Adoption Checklist for Stateful / Control-Plane Projects

If your repository is a stateful server, CLI, or database-backed control plane (closer to `LeanRein` than to a pure numerical kernel like `LeanSonic`), adopt these 5 rules **before** scaling autonomous loops:

1. **Start with `SSOTIr.lean` on Day 1**: Put FSM transitions, closed enums, and numeric cliffs in one Lean IR module and emit runtime + SQL + JSON one-way (`templates/ssot_codegen.toml`).
2. **Push Invariants Down to the Storage Boundary**: Never rely solely on HTTP handler `if` checks; generate SQL `BEFORE INSERT` / `BEFORE UPDATE` triggers from the Lean IR so raw SQL and secondary code paths cannot violate terminal/frozen states.
3. **Ban Presence-Only Wiring Checks**: Pair `[[forbid_handwritten]]` duplicate-literal checks with `guard_mutation_test.py` so every generated constant and policy function is proven to control live execution.
4. **Enforce Real Red→Green Issue Contracts**: A bug-fix regression test is invalid unless it compiles and fails by **assertion** on the parent/pre-fix commit and passes on the fix commit.
5. **Test the Lifecycle Matrix, Not Just the Happy Path**: Every stateful/async operation must be exercised across `{normal, mid-flight cancel, retry/timeout, process restart, golden-DB migration}`.
