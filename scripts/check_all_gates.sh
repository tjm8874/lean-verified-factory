#!/usr/bin/env bash
# One-command 5-Machine-Gate deterministic runner (fail-closed Gate 1).
# Customize via environment variables so any repository can adopt it cleanly:
#   SPEC_CLARIFICATION_DIR  (optional) — verify the decision ledger before building
#   SPEC_CLARIFICATION_PROVE (optional) — try bounded equality proofs for inconclusive topics
#   SPEC_GRADING_LEDGER (optional) — audit historical grading decisions
#   SPEC_GRADING_CLARIFICATION_DIR (optional) — replay trusted Lean clarification cases
#   CYCLE_REQUIREMENTS, CYCLE_REQUIREMENTS_SHA256, CLAUSE_INVENTORY (optional together)
#   TRANSFER_AUDIT_RECEIPT  (optional) — write a fresh dual-mutation receipt for the factory examples
#   LEAN_COVERAGE_BASELINE  (optional) — enable the ratchet with LEAN_COVERAGE_CONFIG
#   LEAN_SPEC_DIR            (default: spec) — Gate 1: Lean 4 lexical + env collectAxioms + `lake build`
#   ALLOW_SKIP_GATE1         (default: 0)    — MUST be explicitly set to 1 to skip missing spec/lake
#   LEAN_ENV_AXIOM_AUDIT     (default: 1)    — Run environment-level `collectAxioms` when lake builds
#   LEAN_SPEC_FAITHFULNESS   (default: 1)    — Run Guard-Aware Junk-Value & Vacuity Linter on spec dir
#   LEAN_ENV_SPEC_AUDIT      (default: 0)    — Inspect compiled theorem types and proofs (requires a build)
#   LEAN_SPEC_MUTATION       (default: 0)    — Try deleting explicit guard premises
#   LEAN_INDEPENDENT_CHECKER (optional)      — "leanchecker", "con-ron", or "comparator"
#   CONSTRUCTIVE_PLAN, CONSTRUCTIVE_PLAN_SHA256 — optional pinned namespace-wide pairs and exemptions
#   THEOREM_REVIEW_FILE, THEOREM_REVIEW_SHA256 — optional pinned compiled review and cost limits
#   JOINT_PLAN, JOINT_PLAN_SHA256, JOINT_PLAN_REPORT — optional pinned joint plan and fresh report
#   THEOREM_LOCKS_FILE       (optional)      — Path to theorem_locks.json to verify statement signatures
#   SSOT_MANIFEST            (optional)      — Gate 2: path to ssot_codegen.toml (Single-Location Lean SSOT guard)
#   AUDIT_LOC_MANIFEST       (optional)      — Gate 2: trusted job's generated LOC manifest
#   AUDIT_LOC_SHA256         (required with manifest) — independent SHA-256 from the protected job
#   AUDIT_MAX_HUMAN_LOC / AUDIT_MAX_FILE_LOC (optional) — limits after validated accounting
#   LEAN_COVERAGE_CONFIG     (optional)      — Gate 2: path to lean_coverage.toml (const/fn/decision Lean coverage gate)
#   STATIC_CMD               (optional)      — Gate 2: e.g. "cargo clippy -- -D warnings"
#   DIFF_TEST_CMD            (optional)      — Gate 3: differential / golden parity command
#   GUARD_MUTATION_CATALOG   (optional)      — Gate 3: path to guards.toml for guard mutation testing
#   ABBA_CMD_A / ABBA_CMD_B  (optional)      — Gate 4: interleaved ABBA perf gate
#   HYGIENE_ROOT             (default: .)    — Gate 5: hygiene + CI SHA-pinning + immutable core check
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LEAN_SPEC_DIR="${LEAN_SPEC_DIR:-spec}"
ALLOW_SKIP_GATE1="${ALLOW_SKIP_GATE1:-0}"
LEAN_ENV_AXIOM_AUDIT="${LEAN_ENV_AXIOM_AUDIT:-1}"
LEAN_SPEC_FAITHFULNESS="${LEAN_SPEC_FAITHFULNESS:-1}"
HYGIENE_ROOT="${HYGIENE_ROOT:-.}"

if [ -n "${CONSTRUCTIVE_PLAN+x}${CONSTRUCTIVE_PLAN_SHA256+x}${CONSTRUCTIVE_DEF+x}${CONSTRUCTIVE_THEOREM+x}" ]; then
  if [ "$LEAN_SPEC_FAITHFULNESS" != 1 ] || [ ! -d "$LEAN_SPEC_DIR" ]; then
    echo "FAIL: construction requirements need a spec directory and faithfulness checks." >&2
    exit 1
  fi
fi

if [ -n "${SPEC_CLARIFICATION_DIR:-}" ]; then
  CLARIFY_ARGS=("$SPEC_CLARIFICATION_DIR")
  if [ "${SPEC_CLARIFICATION_PROVE:-0}" = "1" ]; then CLARIFY_ARGS+=(--prove); fi
  python3 "$SCRIPT_DIR/check_spec_clarification.py" "${CLARIFY_ARGS[@]}"
  unset SPEC_CLARIFICATION_DIR
fi

if [ -n "${SPEC_GRADING_LEDGER+x}${SPEC_GRADING_CLARIFICATION_DIR+x}" ]; then
  GRADING_ARGS=("${SPEC_GRADING_LEDGER:?missing SPEC_GRADING_LEDGER}")
  if [ -n "${SPEC_GRADING_CLARIFICATION_DIR+x}" ]; then
    GRADING_ARGS+=(--clarification-dir "${SPEC_GRADING_CLARIFICATION_DIR:?empty clarification directory}")
  fi
  python3 "$SCRIPT_DIR/check_spec_grading.py" "${GRADING_ARGS[@]}"
  unset SPEC_GRADING_LEDGER SPEC_GRADING_CLARIFICATION_DIR
fi

echo "=== [Gate 1] Formal Verification (Lean 4 — Fail-Closed) ==="
if [ -n "${PROOF_RECEIPT+x}" ]; then
  python3 "$SCRIPT_DIR/proof_receipt.py" "$LEAN_SPEC_DIR" \
    --locks "${THEOREM_LOCKS_FILE:?missing THEOREM_LOCKS_FILE}" \
    --receipt "${PROOF_RECEIPT:?missing receipt path}" \
    --seconds "${PROOF_SECONDS-60}" --heartbeats "${PROOF_HEARTBEATS-200000}"
  unset PROOF_RECEIPT
fi
if [ -d "$LEAN_SPEC_DIR" ]; then
  SPEC_BUILT=0
  if command -v lake >/dev/null 2>&1 && { [ -f "$LEAN_SPEC_DIR/lakefile.lean" ] || [ -f "$LEAN_SPEC_DIR/lakefile.toml" ]; }; then
    (cd "$LEAN_SPEC_DIR" && lake build)
    SPEC_BUILT=1
    if [ "$LEAN_ENV_AXIOM_AUDIT" = "1" ]; then
      python3 "$SCRIPT_DIR/check_lean_axioms.py" "$LEAN_SPEC_DIR" --env-check
    else
      python3 "$SCRIPT_DIR/check_lean_axioms.py" "$LEAN_SPEC_DIR"
    fi
    if [ -n "${LEAN_INDEPENDENT_CHECKER:-}" ]; then
      python3 "$SCRIPT_DIR/check_lean_independent.py" "$LEAN_SPEC_DIR" --checker "$LEAN_INDEPENDENT_CHECKER"
    fi
  elif [ "$ALLOW_SKIP_GATE1" = "1" ]; then
    echo "WARN: lake or lakefile missing; running lexical axiom audit only (ALLOW_SKIP_GATE1=1)."
    python3 "$SCRIPT_DIR/check_lean_axioms.py" "$LEAN_SPEC_DIR"
  else
    echo "FAIL: Gate 1 is fail-closed — lake binary or lakefile missing under '$LEAN_SPEC_DIR'. Set ALLOW_SKIP_GATE1=1 to opt out explicitly." >&2
    exit 1
  fi
  if [ "$LEAN_SPEC_FAITHFULNESS" = "1" ]; then
    FAITH_ARGS=("$LEAN_SPEC_DIR")
    if [ -n "${CONSTRUCTIVE_PLAN+x}${CONSTRUCTIVE_PLAN_SHA256+x}" ]; then
      FAITH_ARGS+=(--constructive-plan "${CONSTRUCTIVE_PLAN:?missing plan}" --constructive-plan-sha256 "${CONSTRUCTIVE_PLAN_SHA256:?missing plan pin}")
    fi
    if [ -n "${CONSTRUCTIVE_DEF+x}${CONSTRUCTIVE_THEOREM+x}" ]; then
      FAITH_ARGS+=(--constructive-pair "${CONSTRUCTIVE_DEF:?missing definition}" "${CONSTRUCTIVE_THEOREM:?missing theorem}")
    fi
    if [ -n "${SPEC_NAMESPACE+x}${IMPL_NAMESPACE+x}" ]; then
      FAITH_ARGS+=(--isolate "${SPEC_NAMESPACE:?missing SPEC_NAMESPACE}" "${IMPL_NAMESPACE:?missing IMPL_NAMESPACE}")
    fi
    if [ "${LEAN_ENV_SPEC_AUDIT:-0}" = "1" ]; then
      if [ "$SPEC_BUILT" != "1" ]; then
        echo "FAIL: LEAN_ENV_SPEC_AUDIT requires a compiled Lean project." >&2
        exit 1
      fi
      FAITH_ARGS+=(--env-check)
    fi
    if [ "${LEAN_SPEC_MODULARITY_STRICT:-0}" = "1" ]; then
      FAITH_ARGS+=(--strict-modularity)
    fi
    if [ "${LEAN_SPEC_MUTATION:-0}" = "1" ]; then
      FAITH_ARGS+=(--spec-mutation)
      if [ -n "${THEOREM_LOCKS_FILE:-}" ]; then
        FAITH_ARGS+=(--locks "$THEOREM_LOCKS_FILE")
      fi
    fi
    python3 "$SCRIPT_DIR/check_lean_spec_faithfulness.py" "${FAITH_ARGS[@]}"
  fi
  if [ -n "${THEOREM_LOCKS_FILE:-}" ]; then
    python3 "$SCRIPT_DIR/check_theorem_locks.py" "$LEAN_SPEC_DIR" --locks "$THEOREM_LOCKS_FILE"
  fi
elif [ "$ALLOW_SKIP_GATE1" = "1" ]; then
  echo "INFO: No $LEAN_SPEC_DIR directory found; skipping Gate 1 (ALLOW_SKIP_GATE1=1)."
else
  echo "FAIL: Gate 1 is fail-closed — '$LEAN_SPEC_DIR' not found. Set ALLOW_SKIP_GATE1=1 to opt out explicitly." >&2
  exit 1
fi

if [ -n "${CYCLE_REQUIREMENTS+x}${CYCLE_REQUIREMENTS_SHA256+x}${CLAUSE_INVENTORY+x}" ]; then
  python3 "$SCRIPT_DIR/check_cycle_consistency.py" "$LEAN_SPEC_DIR" \
    --requirements "${CYCLE_REQUIREMENTS:?missing CYCLE_REQUIREMENTS}" \
    --requirements-sha256 "${CYCLE_REQUIREMENTS_SHA256:?missing CYCLE_REQUIREMENTS_SHA256}" \
    --out "${CLAUSE_INVENTORY:?missing CLAUSE_INVENTORY}"
  unset CYCLE_REQUIREMENTS CYCLE_REQUIREMENTS_SHA256 CLAUSE_INVENTORY
fi

if [ -n "${THEOREM_REVIEW_FILE+x}${THEOREM_REVIEW_SHA256+x}" ]; then
  python3 "$SCRIPT_DIR/check_theorem_locks.py" "$LEAN_SPEC_DIR" --review \
    --locks "${THEOREM_REVIEW_FILE:?missing THEOREM_REVIEW_FILE}" \
    --review-sha256 "${THEOREM_REVIEW_SHA256:?missing THEOREM_REVIEW_SHA256}" --json
  unset THEOREM_REVIEW_FILE THEOREM_REVIEW_SHA256
fi

echo "=== [Gate 2] Static Analysis & Immutable Core ==="
if [ -n "${JOINT_PLAN+x}${JOINT_PLAN_SHA256+x}${JOINT_PLAN_REPORT+x}" ]; then
  python3 "$SCRIPT_DIR/check_joint_plan.py" "$LEAN_SPEC_DIR" \
    --plan "${JOINT_PLAN:?missing JOINT_PLAN}" \
    --plan-sha256 "${JOINT_PLAN_SHA256:?missing JOINT_PLAN_SHA256}" \
    --out "${JOINT_PLAN_REPORT:?missing JOINT_PLAN_REPORT}"
  unset JOINT_PLAN JOINT_PLAN_SHA256 JOINT_PLAN_REPORT
fi

if git rev-parse --is-inside-work-tree >/dev/null 2>&1; then
  python3 "$SCRIPT_DIR/check_immutable_core.py" --base HEAD
else
  echo "INFO: Not a git worktree; skipping git diff immutable check."
fi
# Measure the candidate before any codegen command can overwrite a manual edit.
if [ -n "${AUDIT_LOC_MANIFEST+x}${AUDIT_LOC_SHA256+x}${AUDIT_MAX_HUMAN_LOC+x}${AUDIT_MAX_FILE_LOC+x}" ]; then
  LOC_ARGS=(--repo-root "$HYGIENE_ROOT" --manifest "${AUDIT_LOC_MANIFEST:?missing AUDIT_LOC_MANIFEST}"
            --trusted-sha256 "${AUDIT_LOC_SHA256:?missing AUDIT_LOC_SHA256}")
  if [ -n "${AUDIT_MAX_HUMAN_LOC+x}" ]; then
    LOC_ARGS+=(--max-human-loc "$AUDIT_MAX_HUMAN_LOC")
  fi
  if [ -n "${AUDIT_MAX_FILE_LOC+x}" ]; then
    LOC_ARGS+=(--max-file-loc "$AUDIT_MAX_FILE_LOC")
  fi
  python3 "$SCRIPT_DIR/measure_audit_loc.py" "${LOC_ARGS[@]}"
fi
if [ -n "${SSOT_MANIFEST:-}" ]; then
  python3 "$SCRIPT_DIR/check_ssot_codegen.py" --manifest "$SSOT_MANIFEST" --repo-root "$HYGIENE_ROOT"
fi
if [ -n "${LEAN_COVERAGE_CONFIG:-}" ]; then
  COV_ARGS=("$HYGIENE_ROOT" --config "$LEAN_COVERAGE_CONFIG")
  if [ "${LEAN_COVERAGE_REQUIRE_GO_AST:-0}" = "1" ]; then
    COV_ARGS+=(--require-go-ast)
  fi
  if [ -n "${LEAN_COVERAGE_BASELINE:-}" ]; then
    COV_ARGS+=(--baseline "$LEAN_COVERAGE_BASELINE" --ratchet)
  fi
  python3 "$SCRIPT_DIR/measure_lean_coverage.py" "${COV_ARGS[@]}"
fi
if [ -n "${STATIC_CMD:-}" ]; then
  eval "$STATIC_CMD"
fi

echo "=== [Gate 3] Differential, Golden & Guard-Mutation Tests ==="
if [ -n "${TRANSFER_AUDIT_RECEIPT:-}" ]; then
  python3 "$SCRIPT_DIR/check_transfer_audit.py" --harness-mutation --out "$TRANSFER_AUDIT_RECEIPT"
  unset TRANSFER_AUDIT_RECEIPT
fi
if [ -n "${DIFF_TEST_CMD:-}" ]; then
  eval "$DIFF_TEST_CMD"
else
  echo "INFO: DIFF_TEST_CMD unset; configure your differential/golden test command."
fi
if [ -n "${GUARD_MUTATION_CATALOG:-}" ]; then
  python3 "$SCRIPT_DIR/guard_mutation_test.py" --catalog "$GUARD_MUTATION_CATALOG"
fi

echo "=== [Gate 4] Statistical Performance (ABBA) ==="
if [ -n "${ABBA_CMD_A:-}" ] && [ -n "${ABBA_CMD_B:-}" ]; then
  python3 "$SCRIPT_DIR/abba_gate.py" --cmd-a "$ABBA_CMD_A" --cmd-b "$ABBA_CMD_B"
else
  echo "INFO: ABBA_CMD_A/B unset; skipping runtime ABBA gate."
fi

echo "=== [Gate 5] Repository Hygiene & CI SHA Pinning ==="
python3 "$SCRIPT_DIR/check_hygiene.py" "$HYGIENE_ROOT"

echo "ALL CONFIGURED GATES PASSED."
