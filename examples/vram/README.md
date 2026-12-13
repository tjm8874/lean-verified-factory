# VRAM admission at 64 bits (#20)

For a clean installation, follow the [Codex Cloud setup](../../repro/codex-cloud/README.md)
and select `--suite 20` to recheck the original pin and the extension offline.
The manual steps below also work with an existing toolchain.

Start with the Linux [roundtrip setup](../roundtrip/README.md) including a clean
Anneal fa4cceef8c98c83f76a34fec744513439d46f5bb checkout in ANNEAL_DIR.
Use Lean 4.36.0, Python 3.12 and the pinned x86_64-unknown-linux-gnu
Anneal distribution. Put its rust/bin first among Rust installations
(sibling bin/anneal-rustc-capture, lean/bin/lean and share/anneal/prebuilt/lib).
Use a clean LeanSonic checkout at f8ba0687614b4f6c2cf59c26b04255b7a3f41d9e.

## Whole solver results

The [original LeanSonic solver](https://github.com/tjm8874/LeanSonic/blob/f8ba0687614b4f6c2cf59c26b04255b7a3f41d9e/crates/leansonic-core/src/vram_admission.rs)
and the generated solver both pass Profile v2 verification on the same
experimental Anneal build with `usize::checked_div`. The extension changes
the trusted model. The original Anneal pin still fails to capture the
original solver. Both runs use the same ten required units.

| Directory under units/ | Verified functions | Original pin | Extension |
| --- | --- | ---: | ---: |
| live | Unchanged effective_memory_budget, memory_plan_fits, solve_vram_plan | 2/3 | 3/3 |
| inline | Both budget functions from the [alternate template](units/inline.rs.in) and the emitted solve_vram_plan | 3/3 | 3/3 |
| saturating_sub, saturating_add, saturating_mul | Isolated usize operations | 3/3 | 3/3 |
| guarded | [Alternate max_fit_layers](units/guarded.rs.in) | 1/1 | 1/1 |

### Reproduce the ten receipts

Run from the Factory root with `sonic` pointing at that clean checkout.
Keep `ANNEAL_DIR` and the installed distribution at the original pin.
Set `ext` to a clean checkout of the [experimental fork at 333ea59](https://github.com/tjm8874/anneal/commit/333ea594b2be2b95ccbd22acf592ef60db92be93).
The setup script can also reconstruct this exact commit from the saved
[patch](../../repro/codex-cloud/checked-div.patch) and
[checksum](../../repro/codex-cloud/checked-div.patch.sha256).
The harness checks the Git diff against
SHA-256 `e59fe517d2ff115772af5a5e83dab4a2cc93106a668364040e025900b0639696`
and checks each receipt against model manifest SHA-256
`36b0b6caec835450d3b2a3c3356da9941bb03c473fd7ad9d45498777cbea7a2f`.
Use a fresh output directory each time.

```sh
work=$(mktemp -d)
tc=$(dirname "$(dirname "$(command -v rustc)")")
bins="$work/target/release"
(cd "$ext" && CARGO_TARGET_DIR="$work/target" RUSTC="$tc/bin/rustc" \
  RUSTFLAGS="-Lnative=$tc/lib -C link-args=-Wl,-rpath,$tc/lib" \
  cargo build --locked --release -p anneal-rustc-capture -p cargo-anneal)
VRAM_ANNEAL_EXTENSION="$ext" VRAM_ANNEAL_BIN="$bins" \
  python3 scripts/check_vram_units.py "$sonic" "$work/strict" --jobs 4 --strict
(cd "$work/strict" && sha256sum --quiet -c SHA256SUMS)
python3 scripts/check_vram_solver.py "$sonic" "$work/model"
(cd "$work/model" && sha256sum --quiet -c SHA256SUMS)
```

Expect exit 0, ten entries under `proofs` and `missing: []` in
`strict/summary.json`. The `baseline` field still records the original
pin's failure. Each receipt must have v3 status `selected_unit_verified`,
the requested root, matching Rust inputs, exact Lean specification and
proof hashes, a `Trusted.MirSemantics.UnitTheoremV2` proof, con-ron replay,
containment, no taint, no sorry declarations, only the allowed foundations
and exact artifact inspection. The experimental features are capture_alpha,
mir_ast and mir_semantics. A separate capture must match the verifier's
Captured.lean byte for byte. The two solver checks also compare the ordered
body identities and reject stubs, external bodies and unsupported operations.

### Proof scope

The [original solver proof](units/live/Proof.lean) covers all six captured
bodies from an arbitrary `ValidEntryArgsV2` query. Its [spec](units/live/Spec.lean)
decodes all twelve ModelFootprint fields from the 96 bytes at the actual
caller pointer. The proof follows KV support, KV size, output tier and
plan_bytes. It establishes the block 18 call inputs from entry, executes
the original max_fit_layers, handles the Option borrow and deallocation,
and follows block 19 through normal return. Zero layer cost gives all L
layers. Otherwise the count is min(L, (free − base) / price). The proof
derives base ≤ free and count ≤ L on the paths using ordinary subtraction.
Multiplication and addition retain 64-bit saturation.

The [generated proof](units/solver/Proof.lean) follows its own five bodies.
Both solvers cover unsupported KV, full placement including equality,
insufficient memory and admission after choosing the output tier.
HostPinned can have zero spilled layers. Both proofs check the result
tag, every active field and unchanged caller memory. The budget functions
use the cap and budget rules in Replay.lean with a strict fit inequality,
a bool topology in the generated variant and checked enum tags in live.
The driver in scripts/vram_proof.py uses concrete RunsV2 traces and
evalStepV2_coreCall_contract_ok for the saturating operations.

The [live](units/live/Bridge.lean) and [generated](units/solver/Bridge.lean)
bridges connect each exact Spec.solve to LeanSonic's rustSolveVramPlan for
all four KV modes. A separate [Lean client](units/live/Client.lean) imports
the original receipt's proof and derives `Bridge.original` directly for
the decoded caller input. These Lean checks are outside the receipts.
WellFormedV2 covers fault freedom of reachable prefixes. BehaviorV2
witnesses a finite normal return with the specified result. Uniqueness,
termination of every execution, compiler correspondence, actual OOM
freedom, CUDA and performance are outside this claim.

### Concrete applications of the original proof

The [witness check](units/live/Witness.lean) instantiates the original
theorem with seven valid queries. Each points eight bytes into a caller
allocation. The check derives the actual MIR return and unchanged memory
for zero cost, partial placement, full equality, rejection, unsupported
KV, saturation and one byte below saturation. A separate query with only
95 bytes available for the footprint fails the entry condition. These
examples are outside the ten receipts and the replay counts.

```sh
LEAN_PATH="$work/strict/bridges/live:$work/strict/units/live/solve_vram_plan/mir/lean-lib" \
  "$tc/../lean/bin/lean" -M8192 examples/vram/units/live/Witness.lean
```

### Execution and negative tests

The four Rust variants agree with Lean on 2,616 rows (2,612 synthetic
and four from the saved snapshot). The model command separately compares
the original and guarded layer counts on 20,241 inputs and checks the
model's zero-price rule, maximality and byte bound. The 12 additional
boundary cases include all eight published inputs and four extra cases.

| Change | Rows with changed values | Input set |
| --- | ---: | --- |
| Allow equality in memory_plan_fits | 20 | 2,616 |
| Deduct the unified reserve twice | 117 | 2,616 |
| Decrement resident count | 272 | 2,616 |
| Return zero layers on None | 1 | 12 |
| Require strictly more than the full plan | 3 | 12 |

Each clean rebuild must agree again. The extension run also requires all
five mutated original functions to compile, capture and fail proof checking.
A different instruction trace can break the proof, so the value differences
are checked independently.

### Original pin and separate diagnostics

```sh
unset VRAM_ANNEAL_EXTENSION VRAM_ANNEAL_BIN
python3 scripts/check_vram_units.py "$sonic" "$work/units" --jobs 4
(cd "$work/units" && sha256sum --quiet -c SHA256SUMS)
python3 scripts/check_vram_link.py "$sonic" "$work/link"
(cd "$work/link" && sha256sum --quiet -c SHA256SUMS)
python3 scripts/check_vram_division.py "$sonic" "$work/units" "$ext" "$bins" "$work/division"
(cd "$work/division" && sha256sum --quiet -c SHA256SUMS)
python3 scripts/check_vram_live.py "$work/division" "$work/livecall"
(cd "$work/livecall" && sha256sum --quiet -c SHA256SUMS)
```

On the pin, the unit command expects nine receipts. Adding `--strict`
writes the same report and exits 1 with only `live/solve_vram_plan`
missing. The link experiment checks that failure, then uses a diagnostic
stub and a guarded substitution to study the block 18 call. The guarded
solver has static admission only. No unit receipt uses either workaround.

The division experiment checks Option results for 1/0, 1/2 and MAX/1,
the [original helper](units/LiveLayer.lean.in), the nine earlier receipts
and static admission of the six original solver bodies. Its own report
omits the whole solver run. The livecall experiment checks the conditional
[layer_call](units/live/Call.lean) from block 18 to block 19. The strict
ten-unit run above establishes those preconditions and the subsequent
return independently. The two extra helper receipts and the conditional
check are excluded from the ten.

## Reproduce the original three leaf receipts

From the factory root run

```sh
work=$(mktemp -d)
python3 scripts/check_vram.py "$sonic" "$work/result"
(cd "$work/result" && sha256sum -c SHA256SUMS)
```

Exit 0 means the recorded partial result was reproduced, including the expected
unsupported capture. See summary.json and SHA256SUMS. No release build is involved.

## Original reproduction at 2730497

* Emit.lean instantiates the shared rules for gen/lib.rs. Each of room(x,y)
  (saturating y minus x), strict and within has its own selected-unit
  Profile v1 proof for all unsigned machine words on this target. The harness
  checks pointer width, receipt, con-ron replay, containment, taint and exact
  artifacts in gen/NAME. These are experimental returned-value properties.
* Replay.lean proves the complement identity for saturated addition over Nat.
  The LeanSonic extractor checks synchronization and its own negative case.
  The four copied Lean modules recheck the generated solver model, including
  its budget bound and conditional refinement. See spec/audit.log for axioms.
* Emit.lean also copies a Rust template as gen/generated.rs. This adapter calls
  the same leaf source. The live crate imports three unchanged downstream files
  with a minimal lib.rs. Both are built with rustc edition 2024, overflow checks
  and debug assertions off. probe.rs is linked separately. For each planner
  function the harness requests typed MIR separately, then typechecks each
  successful Captured.lean. No planner has a whole-function proof receipt,
  con-ron replay or verified artifact set. A leaf receipt establishes nothing
  about the template, a second compilation or the downstream caller by itself.
* Both live budget captures use unsigned machine-word saturating core calls.
  Support.lean checks the pinned V2 symbolic admission predicate for these
  operations. The live solver fails earlier at checked_div in max_fit_layers.
  To reproduce just that limitation in a fresh directory run

```sh
d=$(mktemp -d)
echo 'pub fn checked(a:usize,b:usize)->usize { match a.checked_div(b) { Some(q)=>q, None=>0 } }' > "$d/lib.rs"
"$(dirname "$(command -v rustc)")/../../bin/anneal-rustc-capture" capture \
  --crate-root "$d/lib.rs" --crate-name roundtrip --target x86_64-unknown-linux-gnu \
  --source-root "$d" --source-file "$d/lib.rs" --select checked --out-dir "$d/capture"
# expected exit 1, unsupported core call checked_div
```

## Execution only

inputs.txt uses decimal bytes and counts. Rows starting with 0 give both
free amounts, both needs, both reserves and a unified flag. B reports both
remaining budgets and a strict fit. Rows starting with 1 give free VRAM,
ModelFootprint in declaration order, context, sequences and mode.
A reports resident, spilled, head tier, KV mode and total. R reports minimum
and free. U reports unsupported mode. Enum tags follow declaration order.
The Lean solver oracle is LeanSonic's rustSolveVramPlan. Comparisons include
both head tiers, both topologies, threshold neighbours, saturation and
zero-cost layers. Each mutation is compiled separately against a disposable
downstream copy. A successful run with a wrong field is required, followed
by a rebuilt clean match. Logs preserve the first difference and all rows.

The final two rows per GPU replay snapshot.json, recorded once on a running
discrete GPU host without loading weights for this test. measure.py reads
nvidia-smi free/total MiB, Linux MemAvailable KiB and one local safetensors
header plus text_config. To record separately use
`python3 examples/vram/measure.py MODEL_DIR > another.json`.
The model uses the largest expert layer for every layer, separates the head,
and counts remaining tensor payload as fixed. Assume FP16 K and V for each
layer, 2048 tokens, one sequence, 512 MiB device reserve, zero scratch and
proxy, no FLIST. The fit query asks for full device placement with zero host
need and reserve. The solver receives raw free VRAM and applies reserve once.
These are modeling choices. This does not measure allocator overhead,
establish OOM freedom or validate CUDA, performance or distributed binaries.

## Follow-up experiments

Use the same pinned environment and new output directories for each run.

```sh
python3 scripts/check_vram_ops.py "$sonic" "$work/ops" --planner
(cd "$work/ops" && sha256sum --quiet -c SHA256SUMS)
python3 scripts/check_vram.py "$sonic" "$work/strict" --strict
# expected exit 1 on the pin, after saving missing.capture and missing.proof
```

Omit `--planner` for the five small probes alone. The division examples
preserve the two different zero cases. The extracted helper keeps its
original body with an allow(dead_code) attribute for isolated compilation.
Support.lean checks admission by the pinned V2 predicate. Core.lean proves
the three unsigned saturating contracts directly in Anneal's
`execCoreContractOpInfallible` for arbitrary memory and 64-bit inputs.
See each `Check.lean` and `proof.log` for the statement and axiom list.

Projection.lean reads the actual Captured.program in Lean. The kernel
checks the reduced expression against the per-side shape by definitional
equality, then checks the shared Budget or Fits theorem using the cap and
budget definitions copied from Replay.lean. Inputs to exact_fits include
bounds on the two needs. Both topologies and both budget fields are covered.
The included Anneal Lean is 4.35.0, separate from the 4.36.0 replay tool.
The two mutant captures must typecheck, fail the original shape check and
give a different value at a concrete input in Witness.lean.

This projection assumes valid typed, initialized 64-bit inputs, canonical
0/1 tags and the observed two-argument calls and pair representation.
It follows at most 32 blocks per path, ignores storage and move effects,
and does not model faults, unwind or pointer behavior. It has no general
soundness theorem relating it to MIR execution. Neither these proofs nor
replay count as authenticated Anneal unit receipts. The original leaf runs and the V2 unit runs above include con-ron replay,
taint checks and exact artifact inspection.
The historical check_vram.py --strict checks its own required set.
That earlier run lacks the live solver capture and all six planner receipts.
The reproduction guard still requires the known checked_div failure.
Review both that guard and the proof requirements when changing Anneal.
