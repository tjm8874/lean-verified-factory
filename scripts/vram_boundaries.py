"""Additional solver cases, kept independent of the original #20 replay."""

import os
import shutil

from check_roundtrip import require, run
from check_vram import native

MAX = 2**64 - 1
# price, free, is_flist, expected result (all sizes are bytes)
CASES = (
    (0, 0, 0, "R 1 0"),
    (0, 1, 0, "A 3 0 1 0 1"),
    (0, 1, 1, "R 3 1"),
    (0, 3, 0, "A 3 0 0 0 3"),
    (2, 0, 0, "R 1 0"),
    (2, 1, 0, "A 0 3 1 0 1"),
    (2, 6, 0, "A 2 1 1 0 5"),
    (2, 7, 0, "A 3 0 1 0 7"),
    (2, 8, 0, "A 3 0 1 0 7"),
    (2, 9, 0, "A 3 0 0 0 9"),
    (MAX, MAX - 1, 0, "A 0 3 1 0 1"),
    (MAX, MAX, 0, f"A 3 0 0 0 {MAX}"),
)


def boundaries(out):
    root = out / "boundaries"
    root.mkdir()
    shutil.copy(out / "probe.rs", root)
    data = "".join(
        f"1 {free} 0 3 {price} 2 0 1 0 0 0 0 0 {flist} 1 1 0\n"
        for price, free, flist, _ in CASES
    )
    inputs = root / "inputs.txt"
    inputs.write_text(data)
    spec = out / "spec"
    oracle = run(spec, "lean", "--run", "Replay.lean", inputs, env=dict(os.environ, LEAN_PATH=str(spec)))
    (root / "lean.txt").write_text(oracle)
    expected = [case[-1] for case in CASES]
    require(oracle.splitlines() == expected, "solver regression oracle")
    for side in ("gen", "inline", "guarded", "live"):
        dest = root / side
        dest.mkdir()
        for src in (out / side).glob("*.rs"):
            shutil.copy(src, dest)
        require(native(dest, data, side in ("gen", "inline")) == expected, side)

    live = root / "live"
    source = live / "vram_admission.rs"
    original = source.read_text()
    arm = "        _ => expert_layers,"
    require(original.count(arm) == 1, "unexpected max_fit_layers")
    source.write_text(original.replace(arm, "        None => 0,\n" + arm))
    shutil.copy(source, live / "mutated.txt")
    actual = native(live, data)
    (live / "native.txt").rename(live / "mismatch.txt")
    diff = [(i, x, y) for i, (x, y) in enumerate(zip(expected, actual, strict=True)) if x != y]
    require(diff == [(1, "A 3 0 1 0 1", "A 0 3 1 0 1")], "None branch drift")
    source.write_text(original)
    require(native(live, data) == expected, "restore None branch")
    # Equality is accepted by the full solver even though memory_plan_fits is strict.
    test = "full_vram_unembed <= free_vram_bytes"
    require(original.count(test) == 1, "unexpected full-placement comparison")
    source.write_text(original.replace(test, test.replace("<=", "<")))
    shutil.copy(source, live / "full.txt")
    actual = native(live, data)
    (live / "native.txt").rename(live / "full-mismatch.txt")
    full = [(i, x, y) for i, (x, y) in enumerate(zip(expected, actual, strict=True)) if x != y]
    require([i for i, _, _ in full] == [3, 9, 11], "full-placement equality drift")
    source.write_text(original)
    require(native(live, data) == expected, "restore full-placement equality")
    return {"rows": len(expected), "none_to_zero": diff, "full_strict": full, "restored": True}
