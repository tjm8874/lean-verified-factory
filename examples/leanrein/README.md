# LeanRein policy and Store checks

Use the Go and Lean tools in ../roundtrip/README.md. Set LR to a separate
checkout at a2acdd40e7bee72412fe85c5d8f766e9b88030f2. The runner archives
that exact revision and changes only the disposable archive.

```sh
python3 scripts/check_leanrein.py --repo "$LR" --go-lib "$lib" --out "$work/rein"
```

## Existing coverage at the pin

- internal/policy/budget.go and policy.go are extracted into
  spec/LeanRein/Gen/Policy.lean. Proofs/Policy.lean checks their contracts.
  Bridge/Policy.lean already proves full approval refinement and imports
  the two budget rejection implications. See LeanRein issues 91 and 102.
- internal/api/v111_hardening_test.go has policy examples. Store tests
  include store_test.go (reservations) and issue162_test.go (egress).
  API callers in internal/api/server.go and egress_outbox.go enter
  internal/store/ledger.go through Reserve6Tier and PreparePeerDispatch.

## New evidence

The actual policy package is freshly extracted and compared to the committed
extraction modulo namespace. Rules.lean generates a second Go package.
Bridge.lean checks normal return and exact Boolean equality of both versions
for every Int64 triple and every seven-flag tuple. On nonnegative inputs,
budget_math proves permission iff cap and request are both zero, or cap is
positive and used + request fits as mathematical integers. In particular
(0,1,0) passes while an unconditional used + request ≤ cap would fail.
This matches the zero-cap branch and the existing contract.

The executable comparison checks 64-bit Go int and runs 11³ budget cases
through MaxInt64 and all 128 flag combinations. BootstrapProject defaults an
omitted project cap to 5000000 when the legacy field is unset. The explicit
pointer allows zero and rejects negatives. Reserve6Tier rejects negative
requests and uses the daily reserved/settled aggregate for positive project
caps. It skips that sum at zero effective cap. The mathematical proof assumes
nonnegative usage and does not establish validity of every persisted row.

An in-memory Store test checks ledger count, reserved amount, external-effect
count, approval consumption and prepared status. PreparePeerDispatch supplies
external target=true, taint from runs, approval presence, approved status,
nonempty hash, packet SHA-256 equality and run match (NULL also passes).
No transport runs. SQLite, concurrency, callers and delivery remain outside
the pure proofs. Equality mutation breaks budget_live. Ignoring the project
guard incorrectly admits 40+61 under cap 100. The runner restores and reruns
the proof, differential comparison and Store checks.
