# Lean Native

[日本語](README.ja.md) · [Factory](../../README.md) · [Project manifest](lean-native.json)

Use this mode when the application can call its proved Lean function directly. The first integration target is [LeanRein v2](https://github.com/tjm8874/LeanRein), where budget reservation and settlement decisions live in Lean. This smaller example lets you check the process without a database or an external service.

## Run the quota example

From the Factory root, use Python 3.12+ and elan with Lean 4.36.0. **Run only reviewed projects and dependencies.** Compiling Lean, loading modules and running probes execute code on the host. A temporary working directory provides no sandbox. Use synthetic inputs and keep credentials out of the environment and the receipt.

```sh
elan toolchain install leanprover/lean4:v4.36.0
out="$(mktemp -d)/checked"
python3 -B scripts/check_lean_native.py --project examples/lean-native --out "$out"
"$out/bin/quota" 7 3 10
"$out/bin/quota" 7 4 10
cat "$out/receipt.json"
```

The first request fits exactly and prints `allow`. The next exceeds the limit and prints `deny`. [Policy.lean](Quota/Policy.lean) defines `fits` once and proves both its characterization and its behavior at the limit. [Main.lean](Main.lean) parses the arguments and calls `dispatch`, which uses `fits`.

## Read the evidence

| Receipt field | What Factory checked |
| --- | --- |
| `inputs`, `dependencies`, `checker` | SHA-256 of the copied application inputs, declared dependency trees and checking tools. The build starts without the checkout's Lake cache. |
| `audit.module_counts` | Lean collected the axiom dependencies of every declaration in the compiled application modules, including private and partial implementations. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. |
| `audit.rules[].theorems` | Each application theorem's elaborated **statement** names its rule. Review the recorded statements and axioms against the requirement. |
| `audit.rules[].ir_path` | The caller's definition directly references the rule. Lean's compiler intermediate representation (IR) retains a path from `main` through that caller to the rule after proof erasure. |
| `probes`, `binary` | A separate process ran each input against the staged executable. The exit status and UTF-8 bytes of both output streams matched. The published file has the same SHA-256. |

The path is static. It can contain closures or conditional branches. It cannot tell you which branch a particular probe took. The theorems cover their statements. Review the intended requirement, possible vacuity, input conversion, database transactions, network behavior, compiler, runtime and foreign code separately. Keep independent tests for those boundaries and for other language implementations. A receipt is unsigned. Keep it in trusted storage and compare the digest with the file you ship, including any post-build changes.

## Adapt a project

1. Start from [lakefile.toml](lakefile.toml) and [lean-native.json](lean-native.json) beside a pinned [lean-toolchain](lean-toolchain). Use the default source and build directories and one or more `[[lean_exe]]` entries. Set `schema` to 1, `target` to the executable's name and `module` to its root module, which must define `main`. Materialize any generated Lean sources first.
2. For every required link, list the fully qualified `rule`, direct `caller` and one or more `theorems`. Use ordinary safe definitions with `@[noinline]` on the rule and caller to keep their names visible in IR. Move IO and vendored functions outside policy definitions. Factory rejects local opaque, partial or unsafe policy dependencies. It lists partial application implementations and Lean's generated constructor-index implementations separately.
3. Provide at least two probes with different observable outcomes, including one exit code of zero. Each needs a unique `id`, an `args` array and an exact `stdout`, including newlines. `stdin` and `stderr` default to empty strings and `exit` to zero. Probes run in order with a 30-second timeout each. A common `session` gives those probes the same working directory, for example to reopen a database. Otherwise every probe starts in an empty directory.
4. Add the command to the existing Gate 3 test script. Keep the existing gates, theorem locks and coverage checks. Use a new output directory per invocation. Treat a nonzero exit as a failure.

```sh
python3 -B "$FACTORY/scripts/check_lean_native.py" --project native --out "$(mktemp -d)/checked"
```

### Pin a local dependency

Place reviewed source in `native/vendor/<name>`. Use matching `name` and `path` entries in `[[require]]` and the manifest's optional `dependencies` array, in the same order. Add a `boundary` describing the trusted code and the approved tree digest as `sha256`. For example, a SQLite wrapper and its C library belong to this boundary.

```sh
python3 -B "$FACTORY/scripts/check_lean_native.py" --hash-dependency native/vendor/leansqlite
```

Review the digest before pinning it. The checker hashes the sorted JSON mapping of relative paths to file SHA-256 digests. It excludes `.git`, `.lake`, `.DS_Store` and `__pycache__`, rejects symlinks and checks Lake's resolved package list. Regenerating a pin on each run would mask dependency drift.

If a build succeeds but a link fails, inspect `@[noinline]`, unused values and the theorem statement. The [regression tests](../../tests/test_lean_native.py) include an unused reference next to a handwritten copy of the right decision. Its output agrees, but the compiled call is gone.
