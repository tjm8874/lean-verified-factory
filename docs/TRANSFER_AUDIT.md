# Gate 3 transfer audit

Run the audit from the factory root with Python 3.11+, Go 1.23+, and the Lean
toolchain pinned by [the quota example](../examples/lean-native/lean-toolchain).
Use a trusted checkout. The driver compiles and runs code from both examples.

```sh
python3 scripts/check_transfer_audit.py --harness-mutation --seed 59 --count 64 --out transfer.json
python3 -m unittest discover -s tests -p test_transfer_audit.py
```

The first command prints the receipt as JSON and saves an optional copy.
The second runs the same audit plus negative controls as part of the normal
factory test suite. Each command builds its own binaries in a temporary directory.
The driver compiles the [quota CLI](../examples/lean-native/Main.lean) and the
[roundtrip rules](../examples/roundtrip/Rules.lean) into one batch oracle.
The same build runs the original roundtrip emitter to produce the Go policy
and the initial 81 argument pairs. Go implements the quota check independently
with arbitrary-precision integers. Each process receives the same batch.

| Rule | Input domain | Mutations tried on each side |
| --- | --- | --- |
| Quota.fits | Natural numbers from the manifest, machine limits, values above 64 bits and seeded pairs. Check the sum and both neighboring limits. | Force limit 10, make the comparison strict, swap request and limit |
| Add | Unsigned 32-bit words including overflow | Subtract |
| Fits | The same pairs plus equality cases | Reject equality |
| Remaining | Both sides of the capacity boundary | Subtract even when the request exceeds capacity |

For example, a fixed limit of 10 passes all four original quota probes.
It wrongly allows `(7, 3, 9)` and denies `(7, 4, 11)`. The regression test
also suppresses all mutation switches to ensure a harness that always
returns the baseline fails the sensitivity check.

The receipt records the seed, distinct boundary and seeded counts, theorem
references, binary digests and the first difference per rule. A normal
comparison fails on any difference. With `--harness-mutation`, each probe
changes only one side and must produce a different value in the selected
column against the unchanged peer. The receipt includes a witness for each
detected mutation and separate Lean and Go totals. Invalid inputs run in
isolation with exact exit, stdout and stderr checks. Timeouts, malformed
output, missing rows and crashes fail the audit.

The seed reproduces the inputs. Binary digests identify individual builds
and may vary across hosts. The check covers the compiled adapters and
generated Go functions on sampled inputs. It cannot rule out shared mistakes
outside this corpus. The related [Lean Native](../examples/lean-native/README.md)
and [roundtrip](../examples/roundtrip/README.md) checks separately verify
proof links and extracted models. Rust MIR remains in the roundtrip workflow.
