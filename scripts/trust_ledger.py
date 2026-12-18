"""Conservative call closure over the coverage scanner's local evidence (#61)."""

from __future__ import annotations

import re
from collections import defaultdict, deque
from math import isfinite, prod
from pathlib import Path
from typing import Any

CLOSED = "proven_call_closed"
OPEN = "hole_free_open_callee"
RISK = "dynamic_hole_risk"
DECLINED = "declined_explicit_boundary"
UNVERIFIED = "unverified"

_GO_BUILTINS = frozenset(
    [
        "append",
        "cap",
        "clear",
        "close",
        "complex",
        "copy",
        "delete",
        "imag",
        "len",
        "make",
        "max",
        "min",
        "new",
        "panic",
        "print",
        "println",
        "real",
        "recover",
        "bool",
        "byte",
        "complex64",
        "complex128",
        "error",
        "float32",
        "float64",
        "int",
        "int8",
        "int16",
        "int32",
        "int64",
        "rune",
        "string",
        "uint",
        "uint8",
        "uint16",
        "uint32",
        "uint64",
        "uintptr",
    ]
)
_CONTROL = frozenset(
    [
        "if",
        "while",
        "switch",
        "for",
        "return",
        "match",
        "sizeof",
        "alignof",
        "alignas",
        "static_assert",
        "decltype",
        "typeid",
        "else",
        "break",
        "loop",
        "select",
        "catch",
    ]
)
# The scanner has already removed comments and literals and balanced the
# outer braces. Do not consume the opening parenthesis of nested calls.
_CALL = re.compile(
    r"(?P<member>(?:\.|->|>::)\s*)?\b(?P<name>[^\W\d]\w*(?:::\w+)*)"
    r"(?:\s*(?:::)?<[^<>{};()]*>|<<<[^;{}]*?>>>)?\s*(?:(?P<macro>!)\s*)?(?=\()"
)
_OPAQUE = re.compile(r"[\])]\s*\(|\b(?:unsafe|extern)\b|!\s*[\[{]|>\s*>\s*\(")


# Over-approximate names across scopes, including nested slice, tuple and
# struct patterns. Never take the initializer as part of the binding.
_RUST_BIND = re.compile(r"\blet\s+([^=;]+)|\bfor\s+([^;=]+?)\s+in\b")
_CUDA_BIND = re.compile(r"(?:\*\s*(\w+)\s*\)|\b\w+\s+(\w+)\s*=)")
_WORD = re.compile(r"\w+")


def lexical_calls(lang: str, signature: str, body: str) -> list[tuple[str, str]]:
    """Rust/CUDA lexical edges. Keep opaque operators and dispatch visible."""
    calls = []
    if _OPAQUE.search(body) or (
        lang == "rust" and re.search(r"\b(unsafe|extern)\b", signature)
    ):
        calls.append(("dynamic", "indirect/unsafe"))
    if "(" not in body:
        return calls
    if lang == "rust":
        params = signature.partition("(")[2].rpartition(")")[0]
        shadow = set(_WORD.findall(params))
        for left, loop in _RUST_BIND.findall(body):
            shadow.update(_WORD.findall(left or loop))
        # Include destructuring in match arms and closure arguments. The
        # lexical approximation can over-report other names in the arm.
        if "=>" in body:
            for arm in body.split("=>")[:-1]:
                shadow.update(_WORD.findall(arm.rsplit(";", 1)[-1]))
        for args in re.findall(r"(?<!\|)\|([^|]+)\|(?!\|)", body):
            shadow.update(_WORD.findall(args))
    else:
        shadow = set(_WORD.findall(signature.partition("(")[2]))
        shadow.update(a or b for a, b in _CUDA_BIND.findall(body))
    for m in _CALL.finditer(body):
        name = m["name"]
        if name in _CONTROL:
            continue
        kind = "local"
        if m["member"] or m["macro"] or name in shadow:
            kind = "dynamic"
        elif "::" in name:
            kind = "qualified"
        calls.append((kind, name))
    return calls


def _module(root: Path) -> str:
    manifest = root / "go.mod"
    if manifest.is_file():
        m = re.search(
            r'(?m)^\s*module\s+"?([^\s"]+)', manifest.read_text(encoding="utf-8")
        )
        if m:
            return m[1]
    return ""


def _scope(f: Any, packages: dict[str, str]) -> str:
    if f.lang == "go":
        return f.file.rpartition("/")[0] + ":" + packages.get(f.file, "")
    return f.file


def build_ledger(
    root: Path,
    funcs: list[Any],
    packages: dict[str, str],
    selected: set[str] | None,
    boundaries: dict[str, str],
) -> dict[str, Any]:
    """Compute closure on the *whole* graph before counting selected roots.

    Two monotone facts (reaches an unverified function, reaches a dynamic
    call) each traverse a reverse edge at most once, including in cycles.
    """
    if not isinstance(boundaries, dict):
        raise TypeError(
            "coverage.declined_boundaries must map exact targets to reasons"
        )
    for target, reason in boundaries.items():
        if (
            not isinstance(target, str)
            or not re.fullmatch(r"(?:go|rust|cuda):[\w./:+-]+", target)
            or not isinstance(reason, str)
            or not reason.strip()
        ):
            raise ValueError(
                f"declined boundary {target!r} needs a language:target and a reason"
            )
    module = _module(root)
    names: dict[tuple[str, str], int] = {}

    def bind(key: tuple[str, str], index: int) -> None:
        # A duplicate definition cannot be resolved without build/type information.
        names[key] = -1 if key in names else index

    labels = []
    for i, f in enumerate(funcs):
        bind((_scope(f, packages), f.name), i)
        labels.append(f"{f.file}:{f.start_line}:{f.name}")
        if module and f.lang == "go":
            folder = f.file.rpartition("/")[0]
            bind(("/import", (module + "/" + folder).rstrip("/") + "." + f.name), i)

    parents = defaultdict(list)
    records = []
    reasons = {OPEN: {}, RISK: {}}
    used = set()
    for i, f in enumerate(funcs):
        scope = _scope(f, packages)
        row = {"id": labels[i], "local": f.classification, "name": f.name}
        records.append(row)
        if f.classification == UNVERIFIED:
            reasons[OPEN][i] = labels[i]
        for kind, name in f.calls:
            if kind == "import":
                target = names.get(("/import", name))
            elif kind in ("local", "method"):
                target = names.get((scope, name))
            else:
                target = None
            if target is not None and target >= 0:
                parents[target].append(i)
                row.setdefault("callees", []).append(labels[target])
                continue
            if (
                target is None
                and kind == "local"
                and f.lang == "go"
                and name in _GO_BUILTINS
            ):
                continue
            key = f.lang + ":" + name
            if (
                target is None
                and kind in ("import", "qualified", "local")
                and key in boundaries
                and not (f.lang == "go" and kind == "local")
            ):
                used.add(key)
                row.setdefault("boundaries", []).append(key)
                continue
            row.setdefault("unresolved", []).append(key)
            reasons[RISK].setdefault(i, key)

    names.clear()
    for witnesses in reasons.values():
        queue = deque(witnesses)
        while queue:
            child = queue.popleft()
            for parent in parents.get(child, ()):
                if parent not in witnesses:
                    witnesses[parent] = labels[child]
                    queue.append(parent)

    summary = {s: 0 for s in (CLOSED, OPEN, RISK, UNVERIFIED)}
    for i, (row, f) in enumerate(zip(records, funcs)):
        status = CLOSED
        if i in reasons[RISK]:
            status = RISK
        elif f.classification == UNVERIFIED:
            status = UNVERIFIED
        elif i in reasons[OPEN]:
            status = OPEN
        if status in reasons:
            row["witness"] = reasons[status][i]
        row["status"] = status
        if selected is None or f.file in selected:
            summary[status] += 1
        else:
            row["outside_scope"] = True
    total = sum(summary.values())
    return {
        **summary,
        "total": total,
        "call_closed_pct": 100 * summary[CLOSED] / total if total else 0.0,
        DECLINED: len(used),
        "boundaries": [
            {"status": DECLINED, "target": k, "reason": boundaries[k]}
            for k in sorted(used)
        ],
        "functions": records,
    }


def scsc(ledger: dict, evidence: dict | None) -> tuple[float | None, dict]:
    """Missing observations cannot substitute for a successful gate."""
    expected = {"theorem_build", "spec_faithfulness", "ssot_diff"}
    if evidence is not None and (
        not isinstance(evidence, dict)
        or set(evidence) != expected
        or any(
            type(x) not in (float, int) or not 0 <= x <= 1 for x in evidence.values()
        )
    ):
        raise ValueError(f"SCSC requires {sorted(expected)} as fractions in [0,1]")
    metrics = {k: (evidence or {}).get(k) for k in sorted(expected)}
    metrics["call_closed"] = (
        ledger[CLOSED] / ledger["total"] if ledger["total"] else None
    )
    if None in metrics.values():
        return None, metrics
    return prod(metrics.values()) ** 0.25, metrics


def regressions(ledger: dict, base: dict, tolerance: float) -> list[dict]:
    """Never allow percentage tolerance to hide an increased count of holes."""
    previous = base.get("trust_ledger")
    if not isinstance(previous, dict) or any(
        type(previous.get(k)) is not int or previous[k] < 0
        for k in (CLOSED, OPEN, RISK, UNVERIFIED, "total")
    ):
        return [{"rule": "missing_or_invalid_trust_ledger_baseline"}]
    if previous["total"] != sum(previous[k] for k in (CLOSED, OPEN, RISK, UNVERIFIED)):
        return [{"rule": "inconsistent_trust_ledger_baseline"}]
    pct = previous[CLOSED] * 100 / previous["total"] if previous["total"] else 0.0
    if (
        previous.get("call_closed_pct") != pct
        or not isfinite(tolerance)
        or tolerance < 0
    ):
        return [{"rule": "invalid_trust_ledger_comparison"}]
    return [
        {
            "rule": "coverage_ratchet_regression",
            "metric": f"trust_ledger.{k}",
            "actual": ledger[k],
            "baseline": previous[k],
        }
        for k in ("call_closed_pct", OPEN, RISK)
        if (
            ledger[k] + tolerance < pct
            if k == "call_closed_pct"
            else ledger[k] > previous[k]
        )
    ]
