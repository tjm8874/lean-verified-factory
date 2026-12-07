# Case Study: LeanSonic (`v0.1.0` → `v2.19.0`)

This case study documents how the 7-layer deterministic architecture in `lean-verified-factory` operated in real production on **[`tjm8874/LeanSonic`](https://github.com/tjm8874/LeanSonic)** (an NVIDIA Blackwell LLM inference engine written in Rust, CUDA, and Lean 4).

---

## 1. Quantified Autonomy & Low Human Intervention

Measured across the 11-day continuous development window (`2026-11-26` to `2026-12-07`):

| Metric | Measured Value | What It Demonstrates |
| :--- | :---: | :--- |
| **Production Releases Shipped** | **91 releases** (`v0.1.0` → `v2.19.0`) | ~8.3 verified releases per day |
| **Agent Reasoning Turns** | **19,678** (`28,617` tool executions) | Sustained autonomous execution |
| **Human Chat Interventions** | **183** (**`0.93%`** of turns) | **107.5 autonomous turns per human input** (~2.0 touches / release) |
| **Immutable Core Overrides (`human-core-override`)** | **4 / 100** recent merged PRs (**`4%`**) | **96%** of PRs passed without touching axioms, CI, or goldens |
| **Autonomously Sourced Backlog (`autonomous-opt`)** | **79 / 100** recent closed Issues (**`79%`**) | Clean-room scouting + 5-Gate contracts drive continuous improvement |

---

## 2. Why Human Intervention Stayed Below 1%

1. **Agents Cannot Cheat the Grading Harness (`check_immutable_core.py`)**
   - `spec/LeanSonic/Axioms.lean`, `ci/`, `.github/`, `CODEOWNERS`, and `benches/goldens/` are protected.
   - Instead of humans reviewing every diff to ensure tests weren't weakened, CI deterministically rejects unauthorized edits unless a human explicitly grants `human-core-override`.
2. **Whole-Workspace Formal Proof Integrity (`check_lean_axioms.py`)**
   - Every architectural invariant (VRAM conservation, hardware register/SMEM bounds, resting-state quantization error contraction, THP allocation lifecycle) is checked by `lake build` with `0 sorry` and audited across *all* modules.
3. **Bit-Exact Differential Parity Replaces Subjective Review (Gate 3)**
   - Instead of humans eyeballing outputs, every optimization must pass `0-ULP` differential parity (`CPU == GPU`, `C=1 == C=64`, `spec=0 == spec=K`, `16 GB Spilled == 72 GB Resident`).
4. **Statistical Performance Gating Prevents Placebo Optimizations (Gate 4)**
   - Every speed claim is verified with interleaved `A-B-B-A` (`N >= 5`) runs on identical hardware, eliminating thermal drift and cherry-picked runs.
5. **Independent Surprise QA Catches Blind Spots (Gate 5)**
   - A separate periodic auditor triggers every `>= 5` releases to test **untested 3-way feature combinations** and non-standard inputs. One single Surprise QA pass (`#498` -> `v2.6.3`) uncovered and fixed **13 latent edge-case bugs** with zero human debugging.
6. **Prose-to-Code Diet Reduced Token Waste**
   - Moving deterministic checks out of `SKILL.md` into `tools/check_hygiene.py` and `tools/check_all_gates.sh` shrank agent-facing prose by **`-66.5%`** (and local CUDA skill prose by **`-51%`**) while making enforcement 100% reproducible.

---

## 3. Evaluating Agent / Model Changes (`eval_agent_efficiency.py`)

Treating agent configurations as testable hypotheses paid off directly during LeanSonic development. When the main autonomous thread switched models mid-run, `eval_agent_efficiency.py` immediately exposed the exact root cause of slower Issue resolution:

- **Read-only turn ratio (`read_file` loops)** jumped from `14.6%–40.5%` to **`43.4%–55.8%`**
- **Edit density (`edit_file` / turn)** dropped nearly in half (`0.36` → **`0.20`**)
- **Average LLM turn latency** rose `+20–35%` while tool execution time and error rate (`1.5%`) remained unchanged

Because the bottleneck was measured quantitatively from transcript logs rather than guessed, the fix (switching models / resetting stale long threads) was immediately actionable.
