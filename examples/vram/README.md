# VRAM admission at 64 bits (#20)

Start with the Linux [roundtrip setup](../roundtrip/README.md) including a clean
Anneal fa4cceef8c98c83f76a34fec744513439d46f5bb checkout in ANNEAL_DIR.
Use Lean 4.36.0, Python 3.12 and the pinned x86_64-unknown-linux-gnu
Anneal distribution. Put its rust/bin first among Rust installations
(sibling bin/anneal-rustc-capture, lean/bin/lean and share/anneal/prebuilt/lib).
Use a clean LeanSonic checkout at f8ba0687614b4f6c2cf59c26b04255b7a3f41d9e.
## Profile v2 unit proofs

Run from the factory root in a new directory. These commands use separate
outputs so that the model proof never counts as a solver receipt.

```sh
work=$(mktemp -d)
python3 scripts/check_vram_units.py "$sonic" "$work/units" --jobs 4
python3 scripts/check_vram_solver.py "$sonic" "$work/model"
python3 scripts/check_vram_link.py "$sonic" "$work/link"
(cd "$work/link" && sha256sum --quiet -c SHA256SUMS)
(cd "$work/units" && sha256sum --quiet -c SHA256SUMS)
(cd "$work/model" && sha256sum --quiet -c SHA256SUMS)
```

The unit command expects eight fresh Profile v2 selected-unit proofs.
Adding `--strict` also requires both whole solver proofs and exits 1 on
this pin after writing summary.json. The original reproduction and
projection experiments below remain separate.

| Directory under units/ | Proved scope |
| --- | --- |
| live | Unmodified LeanSonic effective_memory_budget and memory_plan_fits |
| inline | Both functions emitted by Emit.lean using [the alternate budget template](units/inline.rs.in) |
| saturating_sub, saturating_add, saturating_mul | Three isolated usize functions through normal return |
| guarded | [Alternate max_fit_layers](units/guarded.rs.in) with explicit zero test and min |

Each result covers every ValidEntryArgsV2 query under the pinned experimental
semantics, including unchanged caller memory. The budget specs use the same
cap and budget definitions as Replay.lean. Topology is a bool for inline
and a checked enum tag for live. The original room-based adapter has only
the projection results below for its two budget functions. The guarded copy
drops const on the private helper to call min on this compiler. No changes
are made to the upstream or downstream checkout.

The generator in scripts/vram_proof.py emits RunsV2 traces and uses
evalStepV2_coreCall_contract_ok to bypass the unsupported symbolic tactic.
The Lean kernel checks every transition against the captured body. The
expected root is UnitTheoremV2. Receipt checks include the complete source
list, exact specification and proof hashes, v3 format, allowed axioms,
containment, empty taint and sorry lists, con-ron and exact artifact inspection.
The pinned features remain capture_alpha, mir_ast and mir_semantics.
The independent capture and verifier capture must agree byte for byte.
The two live mutations must compile and fail proof checking with the original
specification and proof. A changed instruction trace can itself break the
proof. Replay and the projection witnesses independently detect value changes.

The generated and guarded solvers capture, typecheck and pass static admission. The unmodified
downstream solver stops at checked_div. Neither solver has a unit receipt.
The solver command checks equality of a handwritten model of the template
with LeanSonic's generated model across all result fields and four KV modes.
It checks the zero-price rule, maximal layer count and modeled byte bound,
compares the original and guarded private functions on boundary inputs,
and checks matching rustc solver body text. The called helper differs.
The text comparison and model equality do not establish a compiler-level
simulation of the full Rust functions. Deployment, allocator behavior and
CUDA remain out of scope.

The link command first checks the original failure. For diagnosis only,
it then requests a second capture with max_fit_layers declared external
using --assume-stub. The five other bodies must match the guarded capture.
Lean checks signature compatibility and program equality after substituting
the individually captured guarded helper. It rechecks helper behavior at
body index 5 and proves that a call at the solver terminator in block 18
returns to block 19 with the correct result in local 58. This assumes a
live empty destination and valid inputs in locals 59–61. Reachability from
the solver entry, behavior after block 19, and correspondence of checked_div
to the guarded helper remain open. The diagnostic uses no stub for any
unit receipt.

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
replay count as authenticated Anneal unit receipts. The original leaf runs and the V2 unit runs below include con-ron replay,
taint checks and exact artifact inspection.
Strict mode checks the required set independently of the scheduled tasks.
On this pin the live solver capture and all six planner receipts are missing.
The reproduction guard still requires the known checked_div failure.
Review both that guard and the proof requirements when changing Anneal.
