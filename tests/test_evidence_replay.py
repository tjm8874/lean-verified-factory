"""Offline replay contract, including synthetic privacy and restart checks."""

import json
import os
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import unittest
from contextlib import closing
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = ROOT / "examples/continuous-requirements"
sys.path.insert(0, str(ROOT / "scripts"))
from evidence_replay import read_bundle
from replay_requirements import run
from requirement_data import digest, encoded, read_json


class ReplayTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.state = self.root / "replay.sqlite"
        self.data = self.root / "inbox"
        self.data.mkdir()
        for stream in EXAMPLE.glob("*.jsonl"):
            shutil.copyfile(stream, self.data / stream.name)
        self.amend = self.data / "corrections.jsonl"

    def read(self, key):
        return [
            json.loads(line)
            for line in (self.data / (key + ".jsonl")).read_bytes().splitlines()
        ]

    def put(self, key, rows):
        (self.data / (key + ".jsonl")).write_bytes(b"".join(map(encoded, rows)))

    def ingest(self, name="result", **kwargs):
        return run(self.data, self.state, self.root / name, **kwargs)

    def cli(self, name):
        return subprocess.run(
            [
                sys.executable,
                ROOT / "scripts/replay_requirements.py",
                "--input",
                self.data,
                "--state",
                self.state,
                "--out",
                self.root / name,
            ],
            cwd=self.root,
            capture_output=True,
            check=False,
        )

    def test_fixed_probes_and_two_independent_decisions(self):
        before = {f.name: f.read_bytes() for f in EXAMPLE.glob("*.jsonl")}
        result = subprocess.run(
            [sys.executable, EXAMPLE / "reproduce.py", "--out", self.root / "trial"],
            capture_output=True,
            cwd=self.root,
            check=True,
        )
        actual = json.loads(result.stdout)
        self.assertEqual(
            actual["reference_checks"],
            {"LeanRein": "not supplied", "LeanSonic": "not supplied"},
        )
        self.assertEqual(
            actual["observations_sha256"],
            "79202a36e179f9b690cc350d710a5cd40b792feb3f1394ff9b4b01ab6f7b34b7",
        )
        self.assertEqual((actual["split_cases"], actual["reset_mismatches"]), (20, 6))
        self.assertEqual(
            (
                actual["duplicate_proposals_created"],
                actual["newly_affected"],
                actual["applied"],
            ),
            (0, 1, 0),
        )
        self.assertEqual(
            before, {f.name: f.read_bytes() for f in EXAMPLE.glob("*.jsonl")}
        )
        self.assertEqual(
            read_json(self.root / "trial/corrected/report.json")["reconsider"],
            ["demo-pages"],
        )

    def test_retrieval_time_order_and_duplicates(self):
        first = self.ingest()
        e = self.read("evidence")
        e[0]["retrieved_at"] = "2027-04-08T12:01:02Z"
        self.put("evidence", [*reversed(e), e[0]])
        proposals = self.read("proposals")
        proposals[0]["evidence"].reverse()
        self.put("proposals", proposals)
        again = self.ingest("repeat")
        self.assertEqual(first["records"], again["records"])
        self.assertEqual(again["duplicates"]["proposals"], ["chunks", "pages"])
        self.assertEqual(again["next"]["chunks"], "resolve_questions")
        self.assertEqual(
            again["counts"]["duplicates"],
            {"evidence": 4, "proposals": 2, "decisions": 2},
        )
        self.assertEqual(again["counts"]["distinct_references"], 3)
        self.assertEqual(sum(again["counts"]["added"].values()), 0)
        self.assertEqual(again["counts"]["applied"], 0)

    def test_chained_correction_withdrawal_and_late_original(self):
        original = self.ingest()
        one = self.read("corrections")[0]
        two = dict(
            one, action="withdraw", id="withdraw", version="3", supersedes=one["id"]
        )
        self.put("corrections", [two, one])
        amended = self.ingest("changes", corrections=self.amend)
        self.assertEqual(
            amended["changes"],
            {
                "pages": [
                    {"from": "page-sample-a", "to": "withdraw", "action": "withdraw"}
                ]
            },
        )
        self.assertEqual(
            amended["records"]["decisions"], original["records"]["decisions"]
        )
        self.assertEqual(amended["counts"]["withdrawals"], 1)
        self.assertEqual(amended["next"]["pages"], "recheck_evidence")
        old = self.ingest("late")
        self.assertEqual(old["reconsider"], ["demo-pages"])
        self.assertEqual(old["newly_affected"], [])
        self.assertEqual(old["changes"], amended["changes"])
        self.assertIn("demo-pages", (self.root / "late/report.md").read_text())

    def test_bad_inputs_are_atomic_and_retryable(self):
        before = self.ingest()
        original = self.read("corrections")[0]
        for extra in (
            {"version": "1"},
            {"supersedes": "missing"},
            {"kind": "research"},
            {"sha256": "0" * 64},
            {"id": "page-sample-a"},
            {"action": "record"},
            {"retrieved_at": "2026-02-29T00:00:00Z"},
            {"reference": "fixture:unrelated"},
        ):
            with self.subTest(extra=extra):
                self.put("corrections", [dict(original, **extra)])
                with self.assertRaises(ValueError):
                    self.ingest("wrong", corrections=self.amend)
                self.assertFalse((self.root / "wrong").exists())
        self.put("corrections", [original, dict(original, id="fork", version="3")])
        with self.assertRaisesRegex(ValueError, "forked"):
            self.ingest("wrong", corrections=self.amend)
        self.assertEqual(self.ingest("after")["records"], before["records"])

    def test_cyclic_revision_graph_and_unlinked_revisions(self):
        row = self.read("corrections")[0]
        cycle = dict(row, id="other", version="4", supersedes=row["id"])
        for more in (
            [dict(row, supersedes="other"), cycle],
            [dict(row, action="record", supersedes=None)],
        ):
            self.put("evidence", self.read_original_evidence() + more)
            with self.assertRaises(ValueError):
                self.ingest()
            self.assertFalse(self.state.exists())

    def read_original_evidence(self):
        return list(
            map(json.loads, (EXAMPLE / "evidence.jsonl").read_bytes().splitlines())
        )

    def test_missing_links_and_no_invented_approval(self):
        for stream, delta in (
            ("proposals", {"evidence": []}),
            ("proposals", {"evidence": ["lost"]}),
            ("proposals", {"evidence": ["rein-question"] * 2}),
            ("proposals", {"base": "main"}),
            ("decisions", {"simulated": False}),
            ("decisions", {"proposal": "unknown"}),
            ("decisions", {"declaration": "not a qualified name"}),
            ("decisions", {"signature": "fake"}),
        ):
            with self.subTest(delta=delta):
                rows = self.read(stream)
                self.put(stream, [dict(rows[0], **delta), *rows[1:]])
                with self.assertRaises(ValueError):
                    self.ingest()
                self.put(stream, rows)
        proposals = self.read("proposals")
        self.put("proposals", [*proposals, dict(proposals[0], id="alias")])
        with self.assertRaisesRegex(ValueError, "ID changed"):
            self.ingest()

    def test_pins_missing_stream_duplicate_key_and_changed_records(self):
        _, pin = read_bundle(self.data)
        self.ingest(expected=pin)
        rows = self.read("proposals")
        rows[0]["expected"] = "different"
        self.put("proposals", rows)
        with self.assertRaisesRegex(ValueError, "bundle changed"):
            self.ingest("rejected", expected=pin)
        with self.assertRaisesRegex(ValueError, "immutable ID"):
            self.ingest("rejected")
        path = self.data / "proposals.jsonl"
        path.write_text('{"id":"P","id":"Q"}\n')
        with self.assertRaisesRegex(ValueError, "duplicate JSON"):
            self.ingest("rejected")
        path.unlink()
        with self.assertRaisesRegex(ValueError, "missing input"):
            self.ingest("rejected")

    def test_private_values_and_instructions_stay_out_of_public_files_and_cli(self):
        secret = "PRIVATE_FIELD_X867"
        danger = self.root / "executed"
        rows = self.read("evidence")
        content = f"{secret} touch {danger}"
        rows[0].update(
            visibility="private",
            content=content,
            reference=secret,
            sha256=digest(content.encode()),
            id=secret,
        )
        self.put("evidence", rows)
        p = self.read("proposals")
        p[0].update(evidence=[secret], hypothesis=secret)
        self.put("proposals", p)
        d = self.read("decisions")
        d[0].update(id=secret, reason=secret)
        self.put("decisions", d)
        cmd = self.cli("good")
        self.assertEqual(cmd.returncode, 0)
        self.assertFalse(danger.exists())
        private = self.root / "good"
        self.assertIn(secret, (private / "report.json").read_text())
        self.assertNotIn(content, (private / "report.json").read_text())
        public = private / "public"
        self.assertEqual(set(read_json(public / "report.json")), {"counts", "mode"})
        outputs = (
            cmd.stdout + cmd.stderr + b"".join(f.read_bytes() for f in public.iterdir())
        )
        for value in (secret, rows[0]["sha256"], str(self.root)):
            self.assertNotIn(value.encode(), outputs)
        rows[0]["retrieved_at"] = secret
        self.put("evidence", rows)
        failed = self.cli(secret)
        self.assertNotEqual(failed.returncode, 0)
        self.assertNotIn(secret.encode(), failed.stdout + failed.stderr)
        if os.name == "posix":
            for path in [
                self.state,
                private,
                private / "report.json",
                public / "report.json",
            ]:
                self.assertEqual(path.stat().st_mode & 0o077, 0)

    def test_crash_before_and_after_commit(self):
        self.ingest()
        with (
            patch(
                "replay_requirements.markdown",
                side_effect=OSError("stop before commit"),
            ),
            self.assertRaises(OSError),
        ):
            self.ingest("before", corrections=self.amend)
        self.assertEqual(self.ingest("first-retry")["reconsider"], [])
        with (
            patch.object(Path, "rename", side_effect=OSError("stop after commit")),
            self.assertRaises(OSError),
        ):
            self.ingest("after", corrections=self.amend)
        resumed = self.ingest("second-retry", corrections=self.amend)
        self.assertEqual(resumed["reconsider"], ["demo-pages"])
        self.assertEqual(sum(resumed["counts"]["added"].values()), 0)
        self.assertFalse(
            (self.root / "before").exists() or (self.root / "after").exists()
        )

    def test_foreign_state_output_collision_and_corrupted_row(self):
        other = self.root / "foreign.sqlite"
        with closing(sqlite3.connect(other)) as db:
            db.execute("CREATE TABLE unrelated(id)")
        other.chmod(0o600)
        before = other.read_bytes()
        with self.assertRaises(ValueError):
            run(self.data, other, self.root / "foreign")
        self.assertEqual(other.read_bytes(), before)
        self.ingest()
        with self.assertRaisesRegex(ValueError, "output must be new"):
            self.ingest(corrections=self.amend)
        with closing(sqlite3.connect(self.state)) as db:
            db.execute("UPDATE records SET body=x'00' WHERE id='pages'")
            db.commit()
        with self.assertRaisesRegex(ValueError, "checksum"):
            self.ingest("corrupt")
