# Reproduce issues #16–#20 in Codex Cloud

Use the Factory branch `codex/vram20-ops` while its merge into `main` is
pending. Run both commands from the Factory root. The drivers on this branch
fetch the original revisions shown below. They leave your working tree and
the environment's other repositories alone.

## Quick start

Use x86-64 Linux with glibc (tested on Ubuntu 24.04), Python 3.11 or newer,
a C/C++ build toolchain, Git, Bash, curl, GNU tar, gzip, xz, zstd, jq,
dpkg-deb, sha256sum, libgcc and zlib. Allow about 20 GiB of free space for
setup and a full run. On a minimal Ubuntu image the package names are
`build-essential ca-certificates curl git jq python3 xz-utils zlib1g zstd`.
The setup downloads patchelf into the cache. It needs no system Nix, elan,
rustup, GPU, model weights or GitHub token.

1. During [environment setup](https://learn.chatgpt.com/docs/environments/cloud-environments),
   with network access, run

   ```sh
   python3 scripts/setup_codex_cloud.py --leanrein-gitlab
   ```

2. During a task, even with Internet access disabled, run

   ```sh
   out=$(mktemp -d)/verification
   python3 scripts/reproduce_codex_cloud.py --out "$out"
   cat "$out/report.json"
   ```

The second command creates a **new** output directory. It exits successfully
only after the requested checks and writes a final report with the revisions,
tool digests, subprocess exits, log hashes and evidence manifest digests.
A failed command leaves its log and earlier results in the output directory.
Choose a fresh path for the next run. Save the output outside any ephemeral
workspace before retiring the environment.

If the environment starts on `main`, use a separate checkout during setup.
In the task phase use the same directory. This leaves the main checkout intact.

```sh
git clone --branch codex/vram20-ops --single-branch \
  https://github.com/tjm8874/lean-verified-factory.git "$HOME/factory-repro"
cd "$HOME/factory-repro"
python3 scripts/setup_codex_cloud.py --leanrein-gitlab
```

Both drivers use `$HOME/.cache/lean-verified-factory`. To choose another
persistent, dedicated directory, set `FACTORY_CLOUD_HOME` in both phases
or pass the same absolute `--cache` argument twice. Use a private home
directory for the cache. Anneal can reject a cache under a world-writable
parent such as `/tmp`. A temporary `--out` directory is fine. Keep the cache
path fixed because native binaries use it to find their runtime libraries. A repeat
setup validates the cached checkout revisions, patch and executable hashes.
Use a new cache if they differ. Each driver defaults to `--jobs 2` and
accepts 1–4. The historical drivers for #16–#19 retain their own parallelism.

### Downloading LeanRein dependencies

Without the flag, setup uses the configured Go module proxy. In the tested
Cloud environment the proxy redirected the SQLite archive to
`storage.googleapis.com` and the HTTPS connection returned 403. If this
happens, rerun setup with `--leanrein-gitlab` in the same cache. This option
requires HTTPS access to `gitlab.com`. It uses the following upstream tags
for the two large modules needed by the #19 Store tests.

| Module | Tag | Required Git commit |
| --- | --- | --- |
| `modernc.org/sqlite` | `v1.64.0` | [`6a88625bbbb68b6e93f486ee2a6b04e00126e683`](https://gitlab.com/cznic/sqlite/-/commit/6a88625bbbb68b6e93f486ee2a6b04e00126e683) |
| `modernc.org/libc` | `v1.80.1` | [`612e8b0f2f1b1923d5c24c08bc233722500499cd`](https://gitlab.com/cznic/libc/-/commit/612e8b0f2f1b1923d5c24c08bc233722500499cd) |

Setup checks each commit, then [builds Go module archives](modzip.go)
using `golang.org/x/mod/zip` shipped in the SHA-256-checked Go SDK.
It feeds them to `go mod download` through a temporary file proxy and
checks each module and its `go.mod` against the pinned LeanRein `go.sum`.
Other modules still use the configured Go proxy. This changes only how
dependencies are fetched. Both Anneal models and the proof checks stay the same.

To run the optional Factory unit tests after setup, put the pinned Go SDK
first on the search path. The Cloud image may have a placeholder `go`.

```sh
cache=${FACTORY_CLOUD_HOME:-$HOME/.cache/lean-verified-factory}
PATH="$cache/go/bin:$PATH" GOENV=off GOTOOLCHAIN=local \
  python3 -m unittest discover -s tests -v
```

## Run just the VRAM checks

```sh
python3 scripts/reproduce_codex_cloud.py --suite 20 --out "$(mktemp -d)/vram"
```

| Suite | Required result |
| --- | --- |
| `16` | Go Add and Fits, 81 native pairs, Rust MIR add, two emitter mutations and a failed subtraction proof followed by a clean rerun |
| `17` | Separate add, fits and remaining proofs, 81 pairs per language, two audited negative cases and a clean rerun |
| `18` | Reservation invariants, three Rust proofs, Go step, 1,280 pairs plus four retry steps per language, four Go and four Rust mutations |
| `19` | Generated and original LeanRein policy, 1,331 budget cases, 128 authorization cases, isolated Store tests, two mutations and restoration |
| `pinned` | Unmodified Anneal, strict exit 1, **9/10**. Only `live/solve_vram_plan` is missing |
| `extended` | Experimental Anneal, strict exit 0, **10/10**, `missing=[]`, both Lean bridges, original theorem witnesses and 20,241 layer comparisons |
| `20` | Both VRAM runs, including byte-for-byte comparison of the nine shared captures, specifications and proofs |
| `all` | #16 through #20, the default |

Add `--with-diagnostics` to `--suite 20` or `--suite all` to repeat the
[original three leaf proofs](https://github.com/tjm8874/lean-verified-factory/tree/2730497f86a113e2c5eaf3e0f071756ed9b88d6d),
operator probes, projections, diagnostic stub, two additional helper
proofs and conditional block 18 to 19 call. Their results and file
manifests are recorded separately. None contributes to the ten-unit count.

The runner treats **only** the specific pinned failure as a passing control.
It checks the specific `checked_div` failure in both the minimal example and
the original solver's `max_fit_layers` call,
the exact nine requested receipts are present, the original verifier ran
and the harness emitted the expected strict-mode diagnostic. A timeout,
a missing compiler, a different gap or an unverified result fails the test.
The child exit code is recorded in `report.json` even when the outer test passes.

Both VRAM builds require 2,616 matching replay rows (2,612 synthetic plus
four from the [saved host and GPU snapshot](../../examples/vram/snapshot.json)),
12 separate boundary cases, 20/117/272 changed rows in the original mutations
and a clean rebuild. The extension audits all five negative variants.
See the [VRAM proof notes](../../examples/vram/README.md) for the exact contract.

## Sources and trusted changes

| Input | Revision |
| --- | --- |
| Factory #16 | [06e3b46](https://github.com/tjm8874/lean-verified-factory/commit/06e3b4695be738e3e177ea6cc8418f8c790408ec) |
| Factory #17 | [a4295c7](https://github.com/tjm8874/lean-verified-factory/commit/a4295c75ada5b3c9795ca9ec53110f97ef18b09b) |
| Factory #18 | [4fb59c4](https://github.com/tjm8874/lean-verified-factory/commit/4fb59c4b3b8941ee2614081ed0b76f0b16af5915) |
| Factory #19 | [9a357de](https://github.com/tjm8874/lean-verified-factory/commit/9a357dee88ed9abc2df789793de75d9921877cdc) |
| Factory #20 | [cecf948](https://github.com/tjm8874/lean-verified-factory/commit/cecf948520a255191a25c430cd03d1738f81a2fe) |
| LeanRein | [a2acdd4](https://github.com/tjm8874/LeanRein/tree/a2acdd40e7bee72412fe85c5d8f766e9b88030f2) |
| LeanSonic | [f8ba068](https://github.com/tjm8874/LeanSonic/tree/f8ba0687614b4f6c2cf59c26b04255b7a3f41d9e) |
| Original Anneal | [fa4ccee](https://github.com/google/anneal/tree/fa4cceef8c98c83f76a34fec744513439d46f5bb) |
| Experimental fork | [333ea59](https://github.com/tjm8874/anneal/commit/333ea594b2be2b95ccbd22acf592ef60db92be93) on `codex/usize-checked-div` |

**The 10/10 result depends on a changed trusted computing base.** The
[patch](checked-div.patch) changes Rust MIR capture, IR validation and
lowering, Lean MIR syntax, boundary checks and the Profile v2 execution
contract. The added operation accepts only `(usize, usize) → Option<usize>`.
After unsigned width normalization it returns None on a zero divisor and
Some of the integer quotient otherwise, preserving memory. General symbolic
execution remains unsupported for the new operation. Review this new contract
and the compiler capture when interpreting the result. The nine baseline
proofs still run on the unmodified model.

The setup applies the [verified patch](checked-div.patch.sha256) in a
separate clone and uses the fork's [original Git commit object](anneal.commit)
to reconstruct `333ea59`. It checks both the parent and the full tree,
so the build can run without write access or a second download from the fork.
The upstream code excerpts in the patch retain the [Anneal license](Anneal-LICENSE-MIT).

| SHA-256 | Value |
| --- | --- |
| Patch | `e59fe517d2ff115772af5a5e83dab4a2cc93106a668364040e025900b0639696` |
| Original model manifest | `d1ffb7c11c7a6a9413f5fa67be866e536ecdac7cce1cc70c998bd0ff9d10a14d` |
| Extended model manifest | `36b0b6caec835450d3b2a3c3356da9941bb03c473fd7ad9d45498777cbea7a2f` |

The [download lock](downloads.lock) pins Lean 4.36.0 for Go2Lean v0.5.0
and the standalone model, Lean 4.35.0 for Anneal, Go 1.27.5, the Rust nightly
components from 2026-05-31 (rustc f8a08b688) and patchelf. The setup runs
Anneal's own Linux packer, verifies its library locks and installs with
`cargo-anneal setup --local-archive`. Freshly built binary hashes may vary
with build paths. They are recorded locally and checked against the actual
capture binary in each VRAM run. The runner also checks the v3 receipt,
selected root, `UnitTheoremV2`, con-ron replay, exact artifacts, empty
taint and allowed axioms. The host must support Anneal containment through
bubblewrap or Landlock and seccomp. A host without containment fails the run.

The proof concerns selected MIR units under experimental semantics.
For every valid entry it establishes reachable-prefix safety and a finite
normal return with the specified fields and preserved caller memory.
It makes no universal termination, OOM, CUDA, performance or deployed
binary correspondence claim. No downstream checkout is edited.

## Network and evidence

Setup uses HTTPS Git fetches from github.com, release assets from GitHub,
the hosts in `downloads.lock`, go.dev and dl.google.com, Go's module and
checksum services (proxy.golang.org, sum.golang.org and any required redirects)
and Cargo's registry (index.crates.io and static.crates.io).
The [LeanRein download option](#downloading-leanrein-dependencies)
uses gitlab.com for SQLite and libc. Permit redirects
to GitHub release asset storage. The verification process uses the cached Git
objects with `git archive`, `GOPROXY=off` and `CARGO_NET_OFFLINE=true`.

The new proofs compare deterministic artifacts to [reference SHA-256
values](expected.json) taken from the original runs. Receipt timestamps
and local paths vary. The verifier creates fresh receipts for every run.
The repository contains no large evidence archives.

Maintainers can separately retrieve both historical archives from the
**unpublished** Factory draft `verification-16-20-cecf948` using an
authenticated GitHub CLI. Keep these archives private as they include
host-local paths and generated binaries. For integrity checks, use the
[manifest in this checkout](evidence.sha256).

```sh
saved=$(mktemp -d)
gh release download verification-16-20-cecf948 --repo tjm8874/lean-verified-factory --dir "$saved"
python3 scripts/inspect_codex_archives.py "$saved"
```

The last command runs offline after setup. It needs about 5 GiB of
temporary space. It checks both archive digests against this checkout
before extraction and uses only the newly built inspectors. It checks
the [20 published hashes for #16–#19](issue16-19.sha256), the five #20
file manifests, 97 reference outputs and 44 historical positive receipts.
The latter include 14 before and after mutation runs for #16–#18, nine
pinned and ten extended receipts for #20, and 11 from the separate helper
experiment. It never executes programs or scripts from the archives.
Use the reproduction command at the top for fresh proofs.
