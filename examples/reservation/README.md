# Reservation experiment

Use the toolchains and clean Anneal checkout in ../roundtrip/README.md.
From the repository root, use new output directories for each run.

```sh
python3 scripts/check_reservation.py --go-lib "$lib" --out "$work/base" --anneal
python3 scripts/check_reservation.py --go-lib "$lib" --out "$work/mutations" --negative
python3 scripts/check_reservation.py --go-lib "$lib" --out "$work/restored" --anneal
```

Rules.lean defines the three scalar decisions. Model.lean instantiates them on
UInt32 and proves invariants. Emit.lean instantiates them on syntax and emits
the types and scalar source twice. A true commit flag means confirmation.
State codes 0, 1 and 2 denote Open, Reserved and Closed. Invalid codes are
rejected unchanged. The only arithmetic reached on successful reservation is
bounded subtraction and advancement from 0 to 1. Confirmation advances 1 to 2.

| Output field | Arguments in order |
| --- | --- |
| accepted | accept(state, requested, remaining, auth, commit) |
| state | advance(state, accepted) |
| remaining | balance(requested, remaining, accepted && !commit) |

Bridge.lean proves this composition for the extracted Go functions, including
normal return. For Rust, each scalar gets its own all-input MIR proof against
a Rules.lean instantiation on decoded unsigned scalars. Arithmetic is truncated
to 32 bits. The structure adapters, decoding, I/O and native call wiring are
exercised by differential tests only. No MIR claim covers an adapter.
The experiment is independent of production authorization or ledger policy.

The matrix uses five state codes, both operations, both approval values and
eight values per amount. Four more steps pass each binary's output into a
reserve, reserve retry, confirm, confirm retry sequence. The four mutations
test native output detection only. A build failure aborts the run.
