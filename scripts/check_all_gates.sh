#!/usr/bin/env bash
# One-command 5-Machine-Gate deterministic runner.
# Customize via environment variables so any repository can adopt it cleanly:
#   LEAN_SPEC_DIR   (default: spec)          — Gate 1: Lean 4 axiom audit + `lake build`
#   STATIC_CMD      (optional)               — Gate 2: e.g. "cargo clippy -- -D warnings"
#   DIFF_TEST_CMD   (optional)               — Gate 3: differential / golden parity command
#   ABBA_CMD_A / ABBA_CMD_B (optional)       — Gate 4: interleaved ABBA perf gate
#   HYGIENE_ROOT    (default: .)             — Gate 5: hygiene + immutable core check
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LEAN_SPEC_DIR="${LEAN_SPEC_DIR:-spec}"
HYGIENE_ROOT="${HYGIENE_ROOT:-.}"

echo "=== [Gate 1] Formal Verification (Lean 4) ==="
if [ -d "$LEAN_SPEC_DIR" ]; then
  python3 "$SCRIPT_DIR/check_lean_axioms.py" "$LEAN_SPEC_DIR"
  if command -v lake >/dev/null 2>&1 && [ -f "$LEAN_SPEC_DIR/lakefile.lean" -o -f "$LEAN_SPEC_DIR/lakefile.toml" ]; then
    (cd "$LEAN_SPEC_DIR" && lake build)
  else
    echo "INFO: lake not invoked (no lakefile or lake binary not on PATH); static axiom audit passed."
  fi
else
  echo "INFO: No $LEAN_SPEC_DIR directory found; skipping Gate 1."
fi

echo "=== [Gate 2] Static Analysis & Immutable Core ==="
if git rev-parse --is-inside-work-tree >/dev/null 2>&1; then
  python3 "$SCRIPT_DIR/check_immutable_core.py" --base HEAD
else
  echo "INFO: Not a git worktree; skipping git diff immutable check."
fi
if [ -n "${STATIC_CMD:-}" ]; then
  eval "$STATIC_CMD"
fi

echo "=== [Gate 3] Differential & Golden Tests ==="
if [ -n "${DIFF_TEST_CMD:-}" ]; then
  eval "$DIFF_TEST_CMD"
else
  echo "INFO: DIFF_TEST_CMD unset; configure your differential/golden test command."
fi

echo "=== [Gate 4] Statistical Performance (ABBA) ==="
if [ -n "${ABBA_CMD_A:-}" ] && [ -n "${ABBA_CMD_B:-}" ]; then
  python3 "$SCRIPT_DIR/abba_gate.py" --cmd-a "$ABBA_CMD_A" --cmd-b "$ABBA_CMD_B"
else
  echo "INFO: ABBA_CMD_A/B unset; skipping runtime ABBA gate."
fi

echo "=== [Gate 5] Repository Hygiene ==="
python3 "$SCRIPT_DIR/check_hygiene.py" "$HYGIENE_ROOT"

echo "ALL CONFIGURED GATES PASSED."
