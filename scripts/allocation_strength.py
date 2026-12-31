"""Finite two-input policy probe for the constructive-plan example (#82, #90)."""
from itertools import product

from requirement_data import digest, encoded


def evaluate(require_maximal):
    clauses = ["withinBudget", "enough"]
    if require_maximal:
        clauses.append("exhaust_when_short")
    mutants = {
        "zero_when_short": lambda r, a: r if r <= a else 0,
        "uncapped": lambda r, a: r,
        "always_zero": lambda r, a: 0,
        "max_instead_of_min": max,
    }
    rows = {name: dict(differences=0, witness=None, rejected=None) for name in mutants}
    for r, a in product(range(65), repeat=2):
        def accepts(y):
            return y <= a and (r > a or y == r) and (not require_maximal or a > r or y >= a)

        ref = min(r, a)
        if not accepts(ref):
            raise ValueError("reference violates the declared policy")
        for name, mutant in mutants.items():
            actual = mutant(r, a)
            if actual == ref:
                continue
            row = rows[name]
            row["differences"] += 1
            observation = [r, a, ref, actual]
            if row["witness"] is None:
                row["witness"] = observation
            if not accepts(actual) and row["rejected"] is None:
                row["rejected"] = observation
    survivors = [name for name, row in rows.items() if row["differences"] and row["rejected"] is None]
    return dict(inputs=65**2, clauses=clauses, policy_sha256=digest(encoded(clauses)),
                mutants=rows, survivors=survivors, status="UNDERCONSTRAINED" if survivors else "NO_SURVIVORS")


if __name__ == "__main__":
    print(encoded([evaluate(False), evaluate(True)]).decode())
