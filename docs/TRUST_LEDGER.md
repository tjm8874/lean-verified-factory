# Auditing call closure

A generated function that invokes an unverified helper still earns local L1 coverage. To see which assumptions it inherits, run the scanner at the target repository root and inspect `trust_ledger.functions` in the JSON report.

```sh
python3 scripts/measure_lean_coverage.py . --config lean_coverage.toml --require-go-ast --json
python3 scripts/measure_lean_coverage.py . --config lean_coverage.toml --markdown --scsc-inputs gate-results.json
python3 scripts/measure_lean_coverage.py . --config lean_coverage.toml --baseline reviewed.json --ratchet
```

The ledger tracks the local L1, L2, L3 or unverified classification separately from the following statuses.

| Status | Meaning |
| --- | --- |
| `proven_call_closed` | All reachable functions have local evidence and every outgoing call resolves internally or has an explicit boundary. |
| `hole_free_open_callee` | This function has local evidence but reaches an unverified function. |
| `dynamic_hole_risk` | This function or a descendant has an opaque, ambiguous or unresolved call. This status takes precedence even if the local function lacks evidence. |
| `unverified` | This function lacks local evidence and has no known dynamic risk. |
| `declined_explicit_boundary` | A separately counted external target has an explicit reason for exclusion. |

Follow `witness` to the next function ID or unresolved target. The scanner propagates risks through recursive groups by walking reverse edges twice, once per risk. A cycle with local evidence and no exits to risky nodes remains closed. The graph covers all scanned files. When `critical_globs` is set, percentages and function counts use only critical roots, including the effects of calls outside that scope. The boundary count covers distinct targets used anywhere in the graph.

## Boundary policy and enforcement

```toml
[coverage.declined_boundaries]
"go:os.Getpid" = "Process identity comes from the host OS"
"rust:driver::query" = "Device state is supplied by the installed driver"
"cuda:cudaGetLastError" = "Runtime error state belongs to the driver ABI"

[thresholds]
min_call_closed_pct = 80
```

Use exact targets and review every reason. Go targets use the full import path followed by a dot and the exported identifier. A boundary cannot hide a resolved local function or a recognized indirect call. An excluded file alone grants no trust. Review boundaries alongside the code, especially when manually mapping external Rust or CUDA names.

`--require-call-closed` requires a nonempty scope and 100% closure. `--ratchet` blocks drops in the unrounded closed percentage and increases in either open or dynamic counts. Percentage-point tolerance applies only to percentages. Older baselines without a ledger must be regenerated on the reviewed base revision with this scanner using `--write-json reviewed.json`. Keep the baseline outside the change under test. Gate 2 also accepts `LEAN_COVERAGE_BASELINE` alongside `LEAN_COVERAGE_CONFIG`.

## Scoring across gates

Supply measured fractions for the same revision from the trusted verification job. For a binary gate use 1 for success and 0 for failure. For example, a job with one of two specification checks passing and all differential probes matching could supply this `gate-results.json`.

```json
{"theorem_build": 1, "spec_faithfulness": 0.5, "ssot_diff": 1}
```

The score is the fourth root of the product of these fractions and the locally computed closed fraction. A zero component gives zero. Without external observations or without measured functions the score is `null`. The scanner does not authenticate external evidence. Keep this score advisory and enforce each gate independently.

## Limits and reproduction

The label `proven_call_closed` describes closure over the scanner's local evidence. An indexed theorem name alone cannot establish semantic equivalence. Go uses the AST, package directory, root module and named receiver declarations. Unresolved selectors, indexed calls, pointer dispatch and Go fallback parsing carry risk. Rust and CUDA use masked source and resolve unique same-file direct calls. Rust parameter and pattern names (including array and tuple destructuring) conservatively shadow same-file functions across the body. Methods, unsafe blocks, unregistered FFI, macros and unresolved cross-file paths may produce conservative warnings. This scanner cannot account for all compiler expansions, overloaded operators or hidden callbacks. SQLite triggers retain local coverage but carry risk because implicit dispatch is outside this call model.

Run `python3 tests/test_trust_ledger.py` for the mutations, recursive closure, explicit boundaries, CLI, scoring and ratchet checks. Use a Go toolchain to exercise the Go cases.

### Measuring the cost of the ledger

For a repeatable scale check, run the following fixture builder in an empty directory and point each revision's scanner at that directory.

```python
from pathlib import Path

for group in range(100):
    source = "".join(
        f"fn item_{group}_{n}(x: u32) -> u32 {{ if x == 0 {{ 0 }} "
        f"else {{ item_{group}_{(n+1)%100}(x - 1) }} }}\n"
        for n in range(100)
    )
    Path(f"generated_{group:03}.rs").write_text("// Code generated by test\n" + source)
```

This creates 10,000 functions, 10,000 decisions and 100 recursive components. Compare the base and candidate in A-B-B-A order for at least three rounds. Use a fresh Python process per measurement. Time `measure_repository` after module import and before JSON serialization. Record process peak RSS and the number of functions found. The expanded per-function JSON has a separate serialization cost.
