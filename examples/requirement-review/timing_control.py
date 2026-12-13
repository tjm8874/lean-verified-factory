"""Time a public, scripted review with disposable signatures. No private inputs."""

import json
import subprocess
import sys
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

from demo import keypair, submit


def checksum(path):
    return sha256(path.read_bytes()).hexdigest()


def run(*args, expected=0):
    result = subprocess.run(
        args, text=True, capture_output=True, timeout=180, check=False
    )
    if result.returncode not in (
        (expected,) if isinstance(expected, int) else expected
    ):
        raise RuntimeError(f"Fixture failed at {args[1:3]}: {result.stderr[-500:]}")
    return result.stdout


def reference(temp):
    """Verify the signed public retry example from its original Git revision."""
    trace = [sys.executable, "scripts/check_requirement_trace.py"]
    revision = "8a58d71d03a0bac544421ae40247adb5d42e6297"
    folder = Path("examples/requirement-trace")
    inv = temp / "inventory.json"
    pin = run(
        sys.executable,
        "scripts/export_requirement_inventory.py",
        "--repo",
        ".",
        "--commit",
        revision,
        "--scope",
        folder / "scope.json",
        "--out",
        inv,
    ).strip()
    if checksum(inv) != pin:
        raise ValueError("Inventory changed")
    inputs = [
        "--plan",
        "skills/grill-human/assets/retry.json",
        "--units",
        folder / "units.json",
        "--inventory",
        inv,
        "--inventory-sha256",
        pin,
        "--commit",
        revision,
    ]
    doc, head, basis = (temp / name for name in ("approval", "head", "basis.json"))
    for name in ("fixture", "ledger"):
        keypair(temp, name)
    run(
        *trace,
        "prepare",
        *inputs,
        "--approver",
        "fixture",
        "--previous",
        "initial",
        "--out",
        doc,
    )
    run(
        "ssh-keygen",
        "-Y",
        "sign",
        "-f",
        temp / "fixture",
        "-n",
        "factory.approval",
        doc,
    )
    auth = [
        "--approval",
        doc,
        "--signature",
        temp / "approval.sig",
        "--approvers",
        temp / "fixture.allowed",
        "--db",
        temp / "events.db",
    ]
    head.write_text(run(*trace, "append", "--initial", *auth))
    run(
        "ssh-keygen",
        "-Y",
        "sign",
        "-f",
        temp / "ledger",
        "-n",
        "factory.checkpoint",
        head,
    )
    receipt = json.loads(
        run(
            *trace,
            "check",
            *inputs,
            *auth,
            "--checkpoint-signature",
            temp / "head.sig",
            "--checkpoint-sha256",
            checksum(head),
            "--auditors",
            temp / "ledger.allowed",
            "--export-basis",
            basis,
        )
    )
    if (
        receipt["status"] != "PASS"
        or receipt["caller_pending"] != 2
        or receipt["basis_sha256"] != checksum(basis)
    ):
        raise ValueError("Unverified baseline")
    return basis, receipt["basis_sha256"]


def exercise(source, temp, expected="equal"):
    """Exercise the report path using only public controls, never an adoption gate."""
    original = Path("examples/lean-design/retry")
    design = [sys.executable, "scripts/lean_design.py"]
    review = [sys.executable, "scripts/check_requirement_review.py"]
    basis, pin = reference(temp)
    glossary = json.loads((original / "glossary.json").read_bytes())
    if expected == "weaker":
        for example in glossary["rules"][0]["examples"]:
            if example["args"] == [3, True]:
                example["expect"] = True
    gloss = temp / "input.json"
    gloss.write_text(json.dumps(glossary))
    candidate = temp / "candidate"
    run(*design, "guide", source, "--glossary", gloss, "--out", candidate)
    data = json.loads(Path("examples/requirement-review/study.json").read_bytes())
    case = data["cases"][0]
    data["cases"] = [case]
    case.update(
        lean=source.read_text()
        .split("def ", 1)[1]
        .split("end FactoryRules")[0]
        .strip(),
        gold=expected,
        source_sha256=checksum(source),
        basis_sha256=pin,
        comparison={
            "allow_result": "true",
            "bounds": None,
            "glossary_sha256": checksum(candidate / "glossary.json"),
        },
    )
    case["lean"] = "def " + case["lean"]
    study = temp / "study.json"
    study.write_text(json.dumps(data))
    controls = ["--study", study, "--study-sha256", checksum(study)]
    packet, compare, machine, report = (
        temp / name
        for name in ("lean.json", "comparison.json", "machine.json", "report.json")
    )
    run(*review, "prepare", *controls, "--out", packet)
    (handle,) = json.loads(packet.read_bytes())["items"]
    for name in ("reader", "judge"):
        keypair(temp, name)
    # Fixed test answers measure signing/verification, not a worker's response time.
    text = (
        "temporary and fewer than "
        + ("4" if expected == "weaker" else "3")
        + " retries"
    )
    reading = submit(packet, "reading", temp / "reader", {handle: text})
    run(*review, "compare", *controls, *reading, "--out", compare)
    judgment = submit(
        compare,
        "judgment",
        temp / "judge",
        {handle: {"label": expected, "reason": text}},
    )
    delta = temp / "delta"
    run(
        *design,
        "diff",
        original,
        candidate,
        "--basis",
        basis,
        "--basis-sha256",
        pin,
        "--allow-result",
        "true",
        "--out",
        delta,
        expected=(0, 1),
    )
    machine.write_text(
        json.dumps(
            {
                "schema": "factory.machine.v1",
                "results": {
                    case["id"]: json.loads((delta / "Delta.json").read_bytes())
                },
            }
        )
    )
    run(
        *review,
        "score",
        *controls,
        *reading,
        *judgment,
        "--machine",
        machine,
        "--machine-sha256",
        checksum(machine),
        "--out",
        report,
    )
    scored = json.loads(report.read_bytes())
    row = scored["cases"][case["id"]]
    # Two predicates share this rule. Crediting an individual unit is incorrect.
    if (
        row["formal_delta"] not in ("equal", "weaker", "stronger", "mixed")
        or row["machine_scope"] != "rule_only"
        or row["machine_agrees"] is not None
        or not scored["summary"]["report_only"]
    ):
        raise ValueError("Unexpected classification or attribution")
    return row["formal_delta"]


if __name__ == "__main__":
    with TemporaryDirectory() as work:
        print(exercise(Path(sys.argv[1]), Path(work), sys.argv[2]))
