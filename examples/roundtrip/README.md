# Lean → Go/Rust → Lean

This pilot keeps one editable set of scalar rules in [Rules.lean](Rules.lean).
[Emit.lean](Emit.lean) instantiates them with typed source constructors and with
native values. Extracted models are disposable verification inputs. Neither
runtime links Lean. This is a small embedded language for pure decisions.
It does not translate arbitrary Lean programs.

| Rule | Domain | Go acceptance | Rust acceptance |
| --- | --- | --- | --- |
| Add | All pairs of unsigned 32-bit words, sum modulo 2^32 | Equality in GoM and the integer contract | Native comparison. Linux probe also requests scoped MIR verification |
| Fits | Requested size ≤ available capacity, including equality | Equality in GoM and the boolean contract | Scoped MIR proof of unsigned comparison |
| Remaining | available − needed when Fits, otherwise 0 | Equality in GoM | Scoped MIR proof of both branches |

The arithmetic rule exercises overflow in the two languages. Wrapping sums
must not be used to enforce financial or allocation limits. Compare a request
with the remaining capacity after validating the ledger. A successful scalar
proof cannot establish that the caller supplied the right balance.

## Run the local checks

Use Python 3.10+, Go, Rust with edition 2024, elan with Lean 4.36.0 and
[go2lean v0.5.0](https://github.com/kitproj/go2lean/tree/v0.5.0).
From the factory root, with the Go installation directory on PATH, run

```sh
go install github.com/kitproj/go2lean/cmd/go2lean@v0.5.0
work=$(mktemp -d)
cp -R "$(go env GOMODCACHE)/github.com/kitproj/go2lean@v0.5.0/lean" "$work/model"
chmod -R u+w "$work/model"
(cd "$work/model" && lake build Go2Lean)
lib="$work/model/.lake/build/lib/lean"
python3 scripts/check_roundtrip.py --local --go-lib "$lib" --out "$work/local"
```

The output directory must be new. Review the emitted files, extracted
`Factory/Gen/Policy.lean`, `axioms.txt`, `vectors.txt` and `summary.json`.
[Bridge.lean](Bridge.lean) imports only the fresh extraction and the source
rules. All equality proofs require normal return for *every* input. The Go
contract for addition admits exactly the mathematical sum or the sum minus
2^32, given the result type. The three equality proofs must use no axioms.
The contract proofs allow only the three standard Lean foundations.

The driver builds a CGO-disabled Go binary and a Rust binary, then compares
both with the same 9 × 9 Lean oracle. A local pass always records all Rust
MIR fields as unverified. For a mutation check, change only the comparison
in the emitter from `<=` to `<`. A fresh run must fail at `fits_exact`.
Changing only the emitted Rust addition to subtraction must fail native parity.
The Python unit tests use synthetic metadata solely to exercise receipt rejection.

## Experimental Anneal verification

Use a separate x86-64 Linux glibc host. Set `ANNEAL_DIR` to a clean checkout
of [google/anneal at fa4cceef8](https://github.com/google/anneal/tree/fa4cceef8c98c83f76a34fec744513439d46f5bb).
Follow its [alpha setup](https://github.com/google/anneal/blob/fa4cceef8c98c83f76a34fec744513439d46f5bb/docs/alpha.md#try-a-proof)
including the Nix archive and cargo setup. Preserve its cache and pinned toolchain.
The Go proof environment and Anneal run in separate processes. Run from the factory root
with the same Go prerequisites as above.

```sh
python3 scripts/check_roundtrip.py --anneal "$ANNEAL_DIR" --go-lib "$lib" --out "$work/linux"
```

The driver stages the upstream scalar addition proof from that commit as an
external build input, preserving its license notice. The factory supplies
[its own specification](MirSpec.lean.in), embedding the same Rules.lean source.
Anneal checks the proof against the captured MIR and that specific property.
Each run selects one of `add`, `fits`, and `remaining` in the same generated library. The intended result of `add` is the decoded integer sum truncated
to 32 bits. The Rust build requires overflow checks off. A checked-overflow
build, a different target, or a different MIR shape needs its own verification.

The driver requires a fresh schema v3 receipt, Linux containment, the selected
function, matching source and normalized request digests, and untainted status.
Anneal's experimental flag is separate from taint. For this pin the pilot
requires exactly `capture_alpha` (capture), `mir_ast` and `mir_semantics`
(cartridges). It checks `Proof.verify` against `Spec.specs` with the exact
Profile v1 unit theorem type, replay including con-ron, no proof holes and
no specification warnings. The pinned CLI must independently accept
`inspect --verify-artifacts ... --require-exact-artifacts`. For each function, review `<name>/inspect.log`
and `summary.json` alongside the original evidence.
Archive the raw receipt and inspect assumptions, deferred obligations and the
toolchain identities. No saved receipt can be supplied as a substitute for a run.
Missing tools or rejected evidence fail the Linux command.
[The Linux report in #15](https://github.com/tjm8874/lean-verified-factory/issues/15)
records a qualified proof of add, rejection of subtraction at proof audit,
and successful evidence inspection with a server-local adjustment to the
original receipt policy. It covers the reported run only. The subsequent [#16 run](https://github.com/tjm8874/lean-verified-factory/issues/16#issuecomment-7645777766)
reproduced the adjustment on Linux. [#17](https://github.com/tjm8874/lean-verified-factory/issues/17#issuecomment-7645902058)
verified add, fits and remaining separately. Calls, the whole crate and
distributed binaries remain outside those selected-unit proofs.

The comparison and branch proofs use `symRunPaths_sound` over the captured
body. The proof accounts for every valid argument pair and every symbolic
path. A result of zero can mean exact exhaustion or rejection. Read Fits
to distinguish them. After a Linux pass run

```sh
python3 scripts/mutate_roundtrip.py "$work/linux" "$work/negative"
```

This compares each mutant to the fixed oracle and separately requires an
audit proof failure on the mutated MIR using unchanged specifications.

## Extending the pilot

1. Add a typed pure rule, a concrete interpretation and two renderings. Keep unknown
   inputs, bit width, overflow behavior and error results explicit.
2. Prove Go model equality independently of generated annotations. Update
   the receipt scope, theorem checks and boundary vectors together.
3. For each additional Rust function, author a MIR result property and proof,
   select the actual emitted function and require its own successful evidence.
   Retain differential and negative tests even after a proof exists.
4. For LeanRein, start with a budget comparison and keep transactions in Go.
   For LeanSonic, start with a host-side admission calculation and measure
   performance separately. No CPU scalar result covers GPU kernels or timing.

The Lean kernel, translators, compiler configurations and build host remain
trust dependencies. No downstream project, CI policy or release is changed by this pilot.
