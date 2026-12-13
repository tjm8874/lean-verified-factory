"""Fictional round trip with scripted answers and two temporary keys. Never a pilot score."""

import json
import subprocess
import sys
import tempfile
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CLI = ROOT / "scripts/check_requirement_review.py"


def run(*args):
    return subprocess.run(args, check=True, timeout=30, capture_output=True).stdout


def keypair(folder, username):
    key = folder / username
    run("ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-f", key)
    key.with_suffix(".allowed").write_text(
        username + " " + key.with_suffix(".pub").read_text()
    )


def submit(packet, role, key, answers):
    raw = packet.read_bytes()
    response = packet.with_suffix(".answer")
    response.write_text(
        json.dumps(
            {
                "schema": "factory." + role + ".v1",
                "packet_sha256": sha256(raw).hexdigest(),
                "answers": answers,
            },
            ensure_ascii=False,
        )
    )
    run("ssh-keygen", "-Y", "sign", "-n", "factory." + role, "-f", key, response)
    return [
        "--" + role,
        response,
        "--" + role + "-signature",
        response.with_suffix(".answer.sig"),
        "--" + key.name + "s",
        key.with_suffix(".allowed"),
    ]


def demo(folder):
    study = HERE / "study.json"
    controls = [
        "--study",
        study,
        "--study-sha256",
        sha256(study.read_bytes()).hexdigest(),
    ]
    reader, judge = folder / "reader", folder / "judge"
    keypair(folder, "reader")
    keypair(folder, "judge")
    packet = folder / "lean.json"
    run(sys.executable, CLI, "prepare", *controls, "--out", packet)
    drafts = {}
    for handle, source in json.loads(packet.read_bytes())["items"].items():
        # Scripted for the three public examples, including one abstention.
        drafts[handle] = (
            "一時的な失敗で再試行済みが3回未満のときだけ許可する。"
            if "< 3" in source
            else "一時的な失敗で再試行済みが4回未満のときだけ許可する。"
            if "< 4" in source
            else None
        )
    read = submit(packet, "reading", reader, drafts)
    next_packet = folder / "comparison.json"
    run(sys.executable, CLI, "compare", *controls, *read, "--out", next_packet)
    decisions = {}
    for handle, item in json.loads(next_packet.read_bytes())["items"].items():
        description = item["description"]
        if description is None:
            label, reason = "pending", "読み手の説明が未提出。"
        elif "4回" in description:
            label, reason = "weaker", "すでに3回実行した場合も許可される。"
        else:
            label, reason = "equal", "失敗の種類と回数の両方が一致。"
        decisions[handle] = {"label": label, "reason": reason}
    judged = submit(next_packet, "judgment", judge, decisions)
    summary = run(
        sys.executable,
        CLI,
        "score",
        *controls,
        *read,
        *judged,
        "--out",
        folder / "private.json",
    )
    return json.loads(summary)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        report = demo(Path(tmp))
        print(
            json.dumps(
                {
                    "scripted_fixture": True,
                    "independent_review": False,
                    "total": report["total"],
                    "pending": report["pending"],
                    "correct": report["correct"],
                    "threshold_met": report["threshold_met"],
                    "report_only": report["report_only"],
                },
                indent=2,
            )
        )
