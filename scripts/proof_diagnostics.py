"""Conservative diagnostics for Lean 4.36. Read logs as data and never execute a candidate."""

import re
from collections import Counter
from pathlib import Path

from check_theorem_locks import _entries, parse_theorems, statement_sha256
from requirement_data import digest, require

LOCATION = re.compile(r"^(?:error: )?(.+?\.lean):([0-9]+):([0-9]+): (.*)$")
STOP = re.compile(r"^(?:\w+: |Some required targets|[✖✔⚠]|- \S|Build completed)")
ANSI = re.compile(r"\x1b\[[0-9;]*m")
IDENT = r"[A-Za-z_][A-Za-z_0-9']*"
ATOM = rf"(?:{IDENT}|[0-9]+)"
ORDER = re.compile(rf"({ATOM}) (<|>|≤|≥|≠) ({ATOM})")
GUARD = re.compile(rf"({IDENT}) : ({ORDER.pattern})")
LIMIT = 80


def messages(log):
    current = None
    for line in ANSI.sub("", log).splitlines():
        match = LOCATION.fullmatch(line)
        if match or STOP.match(line):
            if current:
                yield current
            current = None
        if match:
            path, ln, col, detail = match.groups()
            if line.startswith("error: ") or detail.startswith("error: "):
                current = (path, int(ln), int(col), [detail.removeprefix("error: ")])
        elif current:
            current[-1].append(line.rstrip())
    if current:
        yield current


def normalize_order(expression):
    match = ORDER.fullmatch(expression)
    if not match:
        return None
    left, op, right = match.groups()
    # Lean prints Nat.ge as ≥, while an equivalent goal can use ≤.
    if op in (">", "≥"):
        return right, {"≥": "≤", ">": "<"}[op], left
    return left, op, right


def guard(lines, goal):
    """Use an actual local fact in one Nat goal, never invent an extra premise."""
    if sum(x.startswith("⊢ ") for x in lines) != 1:
        return None
    target = normalize_order(goal)
    if not target:
        return None
    naturals = set()
    for line in lines:
        if re.fullmatch(rf"(?:{IDENT} )+: Nat", line):
            naturals.update(line.split(" : ")[0].split())
    for line in lines:
        hypothesis = GUARD.fullmatch(line)
        if not hypothesis:
            continue
        name, expression = hypothesis.group(1, 2)
        left, op, right = normalize_order(expression)
        if not naturals.intersection((left, right)) or not all(
            x.isdecimal() or x in naturals for x in (left, right)
        ):
            continue
        if target == (left, op, right):
            return line, f"exact {name}"
        if op == "<" and target == (left, "≤", right):
            return line, f"exact Nat.le_of_lt {name}"
        if op == "<" and left == "0" and target == (right, "≠", "0"):
            return line, f"exact Nat.ne_of_gt {name}"
    return None


def finding(file, line, column, message):
    goals = [x[2:] for x in message if x.startswith("⊢ ")]
    row = {
        "kind": "UNCLASSIFIED",
        "severity": "error",
        "file": file,
        "line": line,
        "column": column,
        "declaration": None,
        "goal": "\n".join(goals) or None,
        "actual": None,
        "expected": None,
        "editable": None,
        "evidence": "\n".join(message).strip(),
        "reason": "この診断から安全な局所修正を特定できません。",
        "suggestion": None,
    }
    mismatch = re.search(
        r"(?m)^has type\n((?:  [^\n]+\n)+)but is expected to have type\n((?:  [^\n]+(?:\n|$))+)",
        row["evidence"],
    )
    if mismatch:
        actual, expected = (s.strip() for s in mismatch.groups())
        row.update(actual=actual, expected=expected, goal=expected)
        if {actual, expected} == {"Nat", "Int"}:
            row.update(
                kind="TYPE_COERCION_MISMATCH",
                reason=f"実際の型は {actual} で、ここでは {expected} が必要です。",
                suggestion="右辺の自然数を Int.ofNat で整数に変換できるか確認してください。"
                if actual == "Nat"
                else "既存の非負性の根拠を確認してください。負数を切り捨てる変換は自動で行いません。",
            )
        else:
            row["reason"] = (
                "型の違いは確認できました。自然数と整数の変換には該当しません。"
            )
    elif goals:
        result = guard(message, row["goal"])
        if result is not None:
            fact, step = result
            row.update(
                kind="MISSING_GUARD_HYP",
                reason=f"局所仮定 {fact} から目標を導けます。",
                suggestion=step,
            )
        else:
            row["reason"] = (
                "表示された仮定から目標を導く手順を特定できません。定理の前提は維持してください。"
            )
    return row


def byte_offset(text, line, column):
    # Lean columns count code points from 0, not UTF-8 bytes. Only LF separates source lines.
    parts = text.split("\n")
    if not (1 <= line <= len(parts) and 0 <= column <= len(parts[line - 1])):
        return None
    return len("\n".join(parts[: line - 1] + [parts[line - 1][:column]]).encode())


def span(decl, offset):
    proof = decl["edit"]
    if not proof or not proof["start"] <= offset < proof["end"]:
        return None
    local = [x for x in proof["haves"] if x["start"] <= offset < x["end"]]
    if local:
        target = min(local, key=lambda x: x["end"] - x["start"])
        return dict(target, scope="have_rhs")
    if proof["haves"]:  # Do not widen a failed local match to include other subproofs.
        return None
    return {"start": proof["start"], "end": proof["end"], "scope": "proof_rhs"}


def source_files(root):
    files = {}
    for f in sorted(root.rglob("*.lean")):
        rel = f.relative_to(root)
        if ".lake" in rel.parts or ".git" in rel.parts or f.name == "lakefile.lean":
            continue
        require(
            not f.is_symlink() and f.resolve().is_relative_to(root),
            "invalid source path",
        )
        files[rel.as_posix()] = f.read_bytes().decode()
    return files


def locate(row, sources, parsed, pins, counts):
    rel = row["file"]
    if rel not in parsed:
        row["blocked"] = "source_not_found_or_unparseable"
        return
    source = sources[rel]
    point = byte_offset(source, row["line"], row["column"])
    if point is None:
        row["blocked"] = "invalid_position"
        return
    matches = [d for d in parsed[rel] if d["proof_start"] <= point < d["proof_end"]]
    if len(matches) != 1:
        row["blocked"] = "outside_proof"
        return
    decl = matches[0]
    name = decl["name"]
    sha = statement_sha256(decl["signature"])
    row.update(
        declaration=name, statement_sha256=sha, source_sha256=digest(source.encode())
    )
    lock = pins.get(name)
    if (
        counts[name] != 1
        or not lock
        or (lock.get("file"), lock["statement_sha256"]) != (rel, sha)
    ):
        row["blocked"] = "missing_ambiguous_or_changed_statement_lock"
        return
    if row["kind"] == "UNCLASSIFIED":
        row["blocked"] = "unknown_failure"
        return
    bounds = span(decl, point)
    if bounds is None or "\r" in source:
        row["blocked"] = "no_safe_local_range"
        return
    start, end = bounds["start"], bounds["end"]
    require(
        decl["proof_start"] < start <= point < end <= decl["proof_end"],
        "invalid proof range",
    )
    body = source.encode()[start:end]
    row["editable"] = dict(bounds, sha256=digest(body))


def diagnose(root, log, exit_code, locks=None):
    root = root.resolve()
    require(root.is_dir() and type(exit_code) is int, "invalid build record")
    sources = source_files(root)
    pins = {x["theorem"]: x for x in _entries(locks)} if locks is not None else {}
    try:
        parsed = parse_theorems(sources) if sources else {}
    except ValueError:
        # Incomplete inventory cannot establish uniqueness, including across modules.
        parsed = {}
    counts = Counter(d["name"] for file in parsed.values() for d in file)
    findings = []
    for path, line, column, message in messages(log):
        raw = Path(path)
        if raw.is_absolute() and raw.is_relative_to(root):
            raw = raw.relative_to(root)
        rel = (
            raw.as_posix()
            if not raw.is_absolute() and ".." not in raw.parts
            else "<external>"
        )
        item = finding(rel, line, column, message)
        locate(item, sources, parsed, pins, counts)
        findings.append(item)
    require(exit_code != 0 or not findings, "build status contradicts error log")
    if not parsed:
        for item in findings:
            item["inventory_reason"] = (
                "構文解析に失敗したか、対象の Lean ファイルがありません。"
            )
        if not findings and not exit_code:
            findings.append(
                {
                    "kind": "UNCLASSIFIED",
                    "severity": "incomplete",
                    "editable": None,
                    "reason": "構文解析に失敗したか、対象の Lean ファイルがありません。証明の範囲は未確認です。",
                }
            )
    if exit_code and not findings:
        findings.append(finding(None, None, None, ["位置情報のないビルド失敗です。"]))
    for path, declarations in parsed.items():
        data = sources[path].encode()
        for decl in declarations:
            start, end = decl["proof_start"], decl["proof_end"]
            lines = data[start:end].count(b"\n") + 1
            if lines > LIMIT:
                findings.append(
                    {
                        "kind": "MONOLITHIC_HAVE_SPLIT",
                        "severity": "advice",
                        "file": path,
                        "line": data[:start].count(b"\n") + 1,
                        "column": None,
                        "declaration": decl["name"],
                        "editable": None,
                        "reason": f"証明が{lines}行あり、目安の{LIMIT}行を超えています。",
                        "suggestion": "再利用する中間結果を型付きの have に分けると、失敗した箇所を限定できます。",
                    }
                )
    return {
        "schema": "factory.proof-diagnostics.v1",
        "mode": "diagnose-only",
        "build_exit_code": exit_code,
        "log_sha256": digest(log.encode()),
        "inventory": "parsed" if parsed else "unavailable",
        "sources": {p: digest(s.encode()) for p, s in sources.items()},
        "findings": findings,
    }
