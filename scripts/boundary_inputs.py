"""Shared deterministic Nat inputs for candidate and implementation checks."""

from __future__ import annotations

from random import Random


def natural_samples(seed: int, count: int, maximum: int) -> list[int]:
    """Hit both ends first, then add count seeded draws, preserving first occurrence."""
    if maximum < 0 or count < 0:
        raise ValueError("count and maximum must be nonnegative")
    rng = Random(seed)
    values = [0, min(1, maximum), max(0, maximum - 1), maximum]
    values.extend(rng.randrange(maximum + 1) for _ in range(count))
    return list(dict.fromkeys(values))
