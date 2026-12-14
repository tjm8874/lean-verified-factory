#!/usr/bin/env python3
"""Replay research and fictional decisions locally. No network, signatures or Lean writes."""

import argparse
import os
import sqlite3
import sys
import tempfile
from contextlib import closing
from pathlib import Path

from evidence_replay import KINDS, read_bundle, replay
from requirement_data import decode, digest, encoded, require, write_new

APP_ID = 0x46524531  # FRE1. Never initialize a database supplied by another tool.
SCHEMA = """CREATE TABLE records (
    kind TEXT NOT NULL, id TEXT NOT NULL, body BLOB NOT NULL, sha256 TEXT NOT NULL,
    PRIMARY KEY (kind,id)
) STRICT"""


def connect(path):
    if not path.exists():
        write_new(path, b"")
        created = True
    else:
        created = False
    require(path.is_file() and not path.is_symlink(), "invalid state path")
    if os.name == "posix":
        require(path.stat().st_mode & 0o077 == 0, "state needs private permissions")
    db = sqlite3.connect(
        path.resolve().as_uri() + "?mode=rw", uri=True, isolation_level=None
    )
    try:
        db.execute("PRAGMA trusted_schema=OFF")
        db.execute("BEGIN IMMEDIATE")
        if created:
            db.execute(f"PRAGMA application_id={APP_ID}")
            db.execute(SCHEMA)
            # A failed first ingestion must leave an empty, retryable store.
            db.commit()
            db.execute("BEGIN IMMEDIATE")
        else:
            require(
                db.execute("PRAGMA application_id").fetchone() == (APP_ID,),
                "foreign state",
            )
            require(
                db.execute(
                    "SELECT sql FROM sqlite_schema WHERE name='records'"
                ).fetchone()
                == (SCHEMA,),
                "state schema mismatch",
            )
        return db
    except Exception:
        db.close()
        raise


def stored_rows(db):
    for kind, key, body, sha in db.execute(
        "SELECT kind,id,body,sha256 FROM records ORDER BY kind,id"
    ):
        require(digest(body) == sha, "invalid stored checksum")
        row = decode(body)
        require(row["id"] == key, "stored ID mismatch")
        yield kind, row


def summary(counts):
    # The public projection is built from integers only. No user-controlled labels,
    # filenames, URLs, free text, IDs, signatures, hashes or exceptions go here.
    lines = [
        "# 調査資料の照合結果",
        "",
        "架空の判断を使った試験です。正本への反映はありません。",
        "",
        "| 記録 | 累計 | 新規 | 再受領 |",
        "|---|---:|---:|---:|",
    ]
    for key, label in zip(KINDS, ("資料の版", "提案", "判断")):
        lines.append(
            f"| {label} | {counts['total'][key]} | {counts['added'][key]} | {counts['duplicates'][key]} |"
        )
    lines.extend(
        [
            "",
            (
                f"参照先は{counts['distinct_references']}件です。今回は訂正{counts['corrections']}件、"
                f"撤回{counts['withdrawals']}件を新たに記録しました。"
            ),
            "",
            (
                f"影響を受ける提案は{counts['affected_proposals']}件です。"
                f"再審議の対象は{counts['affected_decisions']}件で、うち{counts['newly_affected_decisions']}件が今回の追加分です。"
            ),
            "",
        ]
    )
    return "\n".join(lines)


def markdown(report):
    lines = [
        summary(report["counts"]),
        "## 管理者用の対応表",
        "",
        "| 提案 | 規則 | 根拠の版 | 変更と次の確認 |",
        "|---|---|---|---|",
    ]
    tables = report["records"]
    for key, row in sorted(tables["proposals"].items()):
        reasons = report["changes"].get(key, [])
        if reasons:
            revisions = [
                f"`{r['from']}` → `{r['to']}`（{'訂正' if r['action'] == 'correct' else '撤回'}）"
                for r in reasons
            ]
            todo = "、".join(revisions) + "。影響する前提と反例を再検証する"
        elif report["next"][key] == "resolve_questions":
            todo = "根拠の変更なし。未解決の質問を確認する"
        else:
            todo = "根拠の変更なし。提案の反証例を確認する"
        sources = "、".join(f"`{s}`" for s in row["evidence"])
        lines.append(f"| `{key}` | `{row['rule']}` | {sources} | {todo} |")
    lines += [
        "",
        "## 過去の判断と影響先",
        "",
        "| 判断 | 提案 | 以前の判断 | Lean 宣言 | 今回の扱い |",
        "|---|---|---|---|---|",
    ]
    for key, row in sorted(tables["decisions"].items()):
        status = "再審議" if key in report["reconsider"] else "根拠の変更なし"
        lines.append(
            f"| `{key}` | `{row['proposal']}` | {row['outcome']} | `{row['declaration']}` | {status} |"
        )
    return "\n".join(lines) + "\n"


def run(folder, state, output, *, corrections=None, expected=None):
    incoming, pin = read_bundle(folder, corrections)
    if expected is not None:
        require(expected == pin, "input bundle changed")
    require(not output.exists() and not output.is_symlink(), "output must be new")
    require(output.parent.is_dir(), "missing output parent")
    require(state.resolve() != output.resolve(), "state and output must be separate")
    if not state.exists():
        replay(
            [], incoming, pin
        )  # Reject an incomplete first import before creating state.
    with tempfile.TemporaryDirectory(dir=output.parent, prefix=".replay-") as temp:
        target = Path(temp)
        public = target / "public"
        public.mkdir(mode=0o700)
        with closing(connect(state)) as db:
            new, report = replay(stored_rows(db), incoming, pin)
            for kind, row in new:
                body = encoded(row)
                db.execute(
                    "INSERT INTO records VALUES (?,?,?,?)",
                    (kind, row["id"], body, digest(body)),
                )
            write_new(target / "report.json", encoded(report))
            write_new(target / "report.md", markdown(report).encode())
            write_new(
                public / "report.json",
                encoded({"mode": "replay-only", "counts": report["counts"]}),
            )
            write_new(public / "report.md", summary(report["counts"]).encode())
            db.commit()
        # The append is durable before publishing. After a crash, re-run into a new directory.
        require(not output.exists() and not output.is_symlink(), "output already used")
        target.rename(output)
    return report


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--input", required=True, type=Path, help="directory with three JSONL streams"
    )
    p.add_argument(
        "--state", required=True, type=Path, help="private replay SQLite file"
    )
    p.add_argument("--out", required=True, type=Path, help="new local report directory")
    p.add_argument(
        "--corrections", type=Path, help="additional corrections or withdrawals"
    )
    p.add_argument("--expect-sha256", help="independently recorded input bundle digest")
    args = p.parse_args()
    try:
        result = run(
            args.input,
            args.state,
            args.out,
            corrections=args.corrections,
            expected=args.expect_sha256,
        )
    except (
        OSError,
        ValueError,
        TypeError,
        KeyError,
        OverflowError,
        RecursionError,
        sqlite3.Error,
    ):
        # Source paths and parser errors can themselves disclose private material.
        print(
            "Replay rejected. Check the inputs, pinned hashes, dependencies and private paths.",
            file=sys.stderr,
        )
        return 1
    print(summary(result["counts"]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
