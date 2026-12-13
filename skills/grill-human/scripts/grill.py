#!/usr/bin/env python3
"""Interview → controlled Japanese → Lean → checked design guide."""

import argparse
import os
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

import spec_delta
from book import render
from cnl import require
from interview import complete, digest, encode, read_json, review, summary, unanswered
from roundtrip import SCOPE, compile_lean, verify

HERE = Path(__file__).resolve().parent
DEMO = HERE.parent / "assets/retry.json"
TRUST = "入力の Lean コードを実行します。信頼できるファイルだけを指定してください。"


def make_bundle(source, lex=None, graphs=None):
    lex, trace, proof = verify(source, lex, graphs)
    doc = render(lex, trace)
    files = {
        "Design.lean": source,
        "glossary.json": encode(lex),
        "guide.md": doc.encode(),
        "Equivalence.lean": proof.encode(),
        "trace.json": encode(trace),
    }
    return files, lex, trace


def check_dir(path):
    """Recompute all canonical bytes. The extra HTML view is not part of the proof."""
    trace = read_json(path / "trace.json")
    require(
        type(trace) is dict
        and trace.get("namespace") in (SCOPE, "LeanRein.LoopGuards"),
        "不明な形式です",
    )
    source = (path / "Design.lean").read_bytes()
    require(
        digest(source) == trace.get("source_sha256"),
        "Design.lean が変更されています。guide で再生成してください",
    )
    lex = read_json(path / "glossary.json") if trace["namespace"] == SCOPE else None
    files, lex, fresh = make_bundle(source, lex)
    for name, content in files.items():
        require(
            (path / name).read_bytes() == content,
            "再生成した内容と一致しません " + name,
        )
    return lex, fresh


def baseline(trace):
    return digest(
        encode([trace[k] for k in ("namespace", "source_sha256", "glossary_sha256")])
    )


def compare(plan, path):
    require(
        bool(plan["baseline"]) == (path is not None),
        "変更元の指定を確認してください。修正時は --against が必要です",
    )
    if path is None:
        return None
    lex, trace = check_dir(path)
    require(
        trace["namespace"] == SCOPE and baseline(trace) == plan["baseline"],
        "変更元と草案の版が一致しません",
    )
    return lex, {k: r["decisions"] for k, r in trace["records"].items()}


def start(request, old=None):
    require(complete(request), "元の発言を入力してください")
    plan = {
        "format": 1,
        "title": "",
        "request": request,
        "baseline": None,
        "rules": [],
        "questions": [
            {
                "ask": "判断が分かれる具体例では、どの結果を期待しますか。",
                "answer": None,
            }
        ],
    }
    if old:
        lex, trace = old
        require(trace["namespace"] == SCOPE, "revise の対象は FactoryRules です")
        plan.update(
            title=lex["title"],
            baseline=baseline(trace),
            rules=[
                dict(s, sentences=trace["records"][s["name"]]["sentences"])
                for s in lex["rules"]
            ],
        )
        plan["questions"][0]["ask"] = (
            "どの条件で結果を変えますか。これまでと同じ結果にしたい例はありますか。"
        )
    return plan


def save_private(path, plan):
    path.parent.mkdir(parents=True, exist_ok=True)
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
    with os.fdopen(fd, "wb") as f:
        f.write(encode(plan))


def fresh(path):
    require(
        not path.exists() and not path.is_symlink(),
        f"出力先には新しい名前を指定してください {path}",
    )


def publish(path, files, *, private=False):
    fresh(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=path.parent, prefix=".grill-") as d:
        work = Path(d) / "ready"
        work.mkdir(mode=0o700 if private else 0o777)
        for name, content in files.items():
            (work / name).write_bytes(content)
        fresh(path)
        work.rename(path)


def describe(trace):
    totals = trace["summary"]
    print(
        f"全入力での一致を {totals['rules']} 件証明し、具体例を含む {totals['comparisons']:,} 件の入力で照合しました。"
    )


def parser():
    ap = argparse.ArgumentParser(description=__doc__, epilog=TRUST)
    commands = ap.add_subparsers(dest="command", required=True)
    for name, desc in [
        ("start", "聞き取り用の非公開の草案を作る"),
        ("revise", "現行の Lean から修正用の草案を作る"),
        ("review", "未決事項を確認し、合意に使う判定表を出す"),
        ("build", "人が内容を確認した版を Lean と設計書に変換する"),
        ("demo", "架空の回答による再試行の見本を作る"),
        ("guide", "既存の Lean から設計書を再生成する"),
        ("check", "設計書一式を Lean から再生成して照合する"),
        ("diff", "二つの設計書を検証し、許可条件の差を Lean で証明する"),
    ]:
        p = commands.add_parser(
            name,
            help=desc,
            description=desc,
            epilog=TRUST if name not in ("start", "demo") else None,
        )
        if name in ("review", "build"):
            p.add_argument("plan", type=Path)
            p.add_argument("--against", type=Path, help="修正元のディレクトリ")
        if name in ("revise", "check"):
            p.add_argument("bundle", type=Path)
        if name in ("start", "revise"):
            p.add_argument(
                "--request", required=True, help="元の発言。標準入力から読む場合は -"
            )
        if name == "build":
            p.add_argument(
                "--confirmed", required=True, help="合意した版の REVIEW_SHA256"
            )
        if name == "guide":
            p.add_argument("source", type=Path)
            mode = p.add_mutually_exclusive_group(required=True)
            mode.add_argument("--glossary", type=Path)
            mode.add_argument("--loopguards", action="store_true")
        if name == "diff":
            p.add_argument("reference", type=Path)
            p.add_argument("candidate", type=Path)
            p.add_argument(
                "--allow-result", required=True, help="許可を表す値。例 true"
            )
            p.add_argument("--bounds", type=Path, help="要求別の入力範囲または列挙値")
            p.add_argument("--max-cases", type=int, default=4096)
            p.add_argument("--basis", type=Path, help="台帳側の検証済み基準")
            p.add_argument("--basis-sha256", help="台帳側が別に保管した基準の SHA-256")
            p.add_argument("--previous", type=Path, help="変更履歴用の前版")
        if name not in ("review", "check"):
            p.add_argument("--out", type=Path, required=True)
    return ap


def main(argv=None):
    a = parser().parse_args(argv)
    try:
        op = a.command
        if op == "diff":
            fresh(a.out)
            files, status = spec_delta.compare(a, check_dir)
            publish(a.out, files, private=True)
            print(a.out / "Delta.md")
            return status
        if op in ("start", "revise"):
            old = check_dir(a.bundle) if op == "revise" else None
            request = (
                sys.stdin.read(4001).rstrip("\n") if a.request == "-" else a.request
            )
            save_private(a.out, start(request, old))
            print(
                "草案を作成しました。確認事項を具体的な質問に置き換えてください。",
                a.out,
            )
            return 0
        if op == "check":
            _, trace = check_dir(a.bundle)
            describe(trace)
            print("Lean、用語辞書、判定文、図、証明と照合記録が一致しました。")
            return 0
        if op == "guide":
            fresh(a.out)
            source = a.source.read_bytes()
            lex = read_json(a.glossary) if a.glossary else None
            require(a.loopguards or isinstance(lex, dict), "用語辞書を指定してください")
            files, _, trace = make_bundle(source, lex)
        else:
            demo = op == "demo"
            plan = read_json(DEMO if demo else a.plan)
            pending = unanswered(plan)
            require(not pending, "未回答の確認事項\n" + "\n".join(pending))
            lex, graphs, fingerprint = review(plan)
            previous = compare(plan, None if demo else a.against)
            if op == "review":
                print(summary(plan, previous))
                return 0
            if demo:
                print("架空の回答を使った見本です。")
            else:
                require(
                    a.confirmed == fingerprint,
                    "確認した版と一致しません。review からやり直してください",
                )
            fresh(a.out)
            files, _, trace = make_bundle(compile_lean(lex, graphs), lex, graphs)
        publish(a.out, files)
        describe(trace)
        print(a.out / "guide.md")
        return 0
    except (
        OSError,
        ValueError,
        KeyError,
        TypeError,
        IndexError,
        RecursionError,
        subprocess.TimeoutExpired,
    ) as error:
        print("停止しました。", error, file=sys.stderr)
        return 2 if a.command == "diff" else 1


if __name__ == "__main__":
    sys.exit(main())
