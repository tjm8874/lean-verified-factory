"""Exercise the interview boundary, both translations, and the printed decision graph."""

import contextlib
import importlib
import io
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
SKILL = ROOT / "skills/grill-human"
EXAMPLE = ROOT / "examples/lean-design/retry"

with patch.object(sys, "path", [str(SKILL / "scripts"), *sys.path]):
    cnl, interview, kernel, rt, book, grill, loops = (
        importlib.import_module(n)
        for n in (
            "cnl",
            "interview",
            "kernel",
            "roundtrip",
            "book",
            "grill",
            "loopguards",
        )
    )


def demo():
    return interview.read_json(grill.DEMO)


def cli(*args):
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        status = grill.main(list(map(str, args)))
    return status, out.getvalue(), err.getvalue()


def alternate():
    """Same inputs and glossary, different meaning at precisely the old upper bound."""
    p = demo()
    p["questions"][0]["answer"] = "初回を除き最大4回"
    rule = p["rules"][0]
    rule["sentences"][1] = rule["sentences"][1].replace("3回未満", "4回未満")
    rule["examples"][2]["expect"] = True
    return p


def numeric(rid, word, answers):
    return {
        "id": rid,
        "name": "limit" + rid,
        "topic": "上限",
        "question": "出荷できるか",
        "inputs": [{"name": "qty", "type": "Nat", "label": "数量", "unit": "個"}],
        "outcomes": {"0": "保留する", "2": "出荷する"},
        "sentences": [
            f"判定1　数量が2個{word}なら、出荷する。そうでなければ、保留する。"
        ],
        "examples": [{"args": [i], "expect": a} for i, a in enumerate(answers, 1)],
    }


RELATIONS = [
    ("未満", [2, 0, 0]),
    ("以下", [2, 2, 0]),
    ("以上", [0, 2, 2]),
    ("を超える", [0, 0, 2]),
    ("と等しい", [0, 2, 0]),
]


class InterviewTests(unittest.TestCase):
    def test_unanswered_private_draft_cannot_be_built(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "draft.json"
            out = Path(d) / "book"
            with patch.object(sys, "stdin", io.StringIO("伝票が多い日は保留\n")):
                self.assertEqual(cli("start", "--request", "-", "--out", path)[0], 0)
            self.assertEqual(path.stat().st_mode & 0o077, 0)
            self.assertNotEqual(
                cli("start", "--request", "上書き", "--out", path)[0], 0
            )
            self.assertEqual(interview.read_json(path)["request"], "伝票が多い日は保留")
            code, stdout, err = cli("review", path)
            self.assertEqual(code, 1)
            self.assertNotIn("REVIEW_SHA256", stdout)
            self.assertIn("未回答", err)
            self.assertEqual(
                cli("build", path, "--confirmed", "0" * 64, "--out", out)[0], 1
            )
            self.assertFalse(out.exists())

    def test_bad_or_unknown_data_block_review(self):
        for field, value in [
            ("id", "章"),
            ("name", "def"),
            ("name", "name\n#eval 1"),
            ("question", "<script>"),
            ("topic", "未定"),
            ("alias", "ignored"),
        ]:
            p = demo()
            p["rules"][0][field] = value
            with self.subTest(field=field, value=value), self.assertRaises(ValueError):
                interview.review(p)
        for word in ("未確認", None, "?", "  ", "TBD"):
            p = demo()
            p["questions"][1]["answer"] = word
            with self.assertRaisesRegex(ValueError, "未回答"):
                interview.review(p)
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "test"
            path.write_text(
                '{"inputs":[{"type":"Bool","type":"Nat"}]}', encoding="utf8"
            )
            with self.assertRaisesRegex(ValueError, "重複"):
                interview.read_json(path)

    def test_no_hidden_boolean_to_number_coercion_or_missing_boundary(self):
        for i, ex in [
            (0, {"args": [False, True], "expect": True}),
            (0, {"args": [0, 1], "expect": True}),
            (0, {"args": [0, True], "expect": 1}),
            (0, {"args": [-1, True], "expect": True}),
            (0, {"args": [2, True], "expect": True}),
            (2, {"args": [6, True], "expect": False}),
            (4, {"args": [7, True], "expect": False}),
        ]:
            p = demo()
            p["rules"][0]["examples"][i] = ex
            with self.subTest(example=ex), self.assertRaises(ValueError):
                interview.review(p)

    def test_threshold_error_detected_even_when_all_examples_are_well_typed(self):
        p = demo()
        lines = p["rules"][0]["sentences"]
        lines[1] = lines[1].replace("未満", "以下")
        with self.assertRaisesRegex(ValueError, "期待値"):
            interview.review(p)

    def test_fixed_vocabulary_order_and_no_invisible_conditions(self):
        for i, old, new in [
            (0, "判定2", "判定1"),
            (0, "判定2", "判定3"),
            (0, "判定2に進む", "再試行する"),
            (1, "3回", "03回"),
            (1, "3回", "3秒"),
            (1, "未満", "ぐらい"),
            (1, "再試行しない", "再試行する"),
            (1, "判定2", "判定3"),
        ]:
            p = demo()
            lines = p["rules"][0]["sentences"]
            lines[i] = lines[i].replace(old, new)
            with self.subTest(new=new), self.assertRaises(ValueError):
                interview.review(p)
        p = demo()
        r = p["rules"][0]
        r["inputs"][1]["predicate"] = "再試行回数が3回未満"
        with self.assertRaisesRegex(ValueError, "複数"):
            cnl.read_condition(r["inputs"][1]["predicate"], r)

    def test_units_must_agree_even_for_named_limits(self):
        rule = numeric("R02", "未満", [2, 0, 0])
        rule["inputs"].append(
            {"name": "bound", "type": "Nat", "label": "上限", "unit": "秒"}
        )
        with self.assertRaises(ValueError):
            cnl.read_condition("数量が上限未満", rule)
        rule["inputs"][1]["unit"] = "個"
        self.assertEqual(
            cnl.read_condition("数量が上限未満", rule),
            ("lt", ("var", "qty"), ("var", "bound")),
        )

    def test_glossary_explanation_is_reviewed_but_never_an_executable_condition(self):
        p = demo()
        lex, graphs, tag = interview.review(p)
        self.assertIn("初回の送信を除いた再送済みの回数", interview.summary(p))
        p["rules"][0]["inputs"][0]["meaning"] = "送信した回数"
        words, other, changed = interview.review(p)
        self.assertNotEqual(tag, changed)
        self.assertEqual(rt.compile_lean(lex, graphs), rt.compile_lean(words, other))
        self.assertIn("入力の意味", interview.changes((lex, graphs), words, other)[0])

    def test_each_operator_and_numeric_code(self):
        for word, answers in RELATIONS:
            spec = numeric("R02", word, answers)
            interview.check_spec({k: v for k, v in spec.items() if k != "sentences"})
            rows = cnl.parse(spec["sentences"], spec)
            interview.check_examples(rows, spec)
            self.assertEqual(
                [int(cnl.run(rows, {"qty": n})) for n in range(1, 4)], answers
            )

    def test_digest_binds_even_answer_only_edits_and_no_output_is_left(self):
        p = demo()
        fingerprint = interview.review(p)[2]
        p["questions"][0]["answer"] += "。"
        self.assertNotEqual(interview.review(p)[2], fingerprint)
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "p"
            grill.save_private(path, p)
            out = Path(d) / "new"
            code, _, err = cli("build", path, "--out", out, "--confirmed", fingerprint)
            self.assertEqual(code, 1)
            self.assertIn("確認した版", err)
            self.assertFalse(out.exists())

    def test_changed_behavior_rendered_with_a_concrete_witness(self):
        old = interview.review(demo())[:2]
        p = alternate()
        text = interview.summary(p, old)
        self.assertIn(
            "3回、一時的な失敗=はい　再試行しない（false）→ 再試行する（true）", text
        )
        p["baseline"] = "a" * 64
        with self.assertRaisesRegex(ValueError, "against"):
            grill.compare(p, None)
        original = interview.read_json(EXAMPLE / "trace.json")
        with (
            patch.object(grill, "check_dir", return_value=(old[0], original)),
            self.assertRaisesRegex(ValueError, "一致しません"),
        ):
            grill.compare(p, EXAMPLE)

    def test_lean_instances_fail_closed(self):
        with self.assertRaisesRegex(ValueError, "non-standard"):
            kernel.term(
                ["LT.lt", ["Nat"], ["alternateOrder"], ["var", 0], ["var", 1]],
                ["a", "b"],
            )
        with self.assertRaisesRegex(ValueError, "unrecognized"):
            kernel.term(
                [
                    "ite",
                    ["Nat"],
                    ["Eq", ["Bool"], ["var", 0], ["Bool.true"]],
                    ["foreign"],
                    ["var", 1],
                    ["var", 2],
                ],
                ["a", "b", "c"],
            )

    def test_existing_or_symlinked_output_is_never_replaced(self):
        with tempfile.TemporaryDirectory() as d:
            dest = Path(d) / "dest"
            dest.symlink_to(Path(d) / "missing")
            with self.assertRaises(ValueError):
                grill.publish(dest, {"a": b"b"})
            self.assertTrue(dest.is_symlink())
            self.assertEqual(cli("demo", "--out", d)[0], 1)


class PrintedGuideTests(unittest.TestCase):
    def setUp(self):
        self.lex, self.graphs, _ = interview.review(demo())
        self.trace = interview.read_json(EXAMPLE / "trace.json")
        record = self.trace["records"]["canRetry"]
        self.assertEqual(
            interview.encode(record["decisions"]),
            interview.encode(self.graphs["canRetry"]),
        )
        record["decisions"] = self.graphs["canRetry"]
        self.doc = (EXAMPLE / "guide.md").read_text(encoding="utf8")

    def test_rebuild_checked_in_example_from_its_decisions(self):
        self.assertEqual(
            rt.compile_lean(self.lex, self.graphs),
            (EXAMPLE / "Design.lean").read_bytes(),
        )
        self.assertEqual(
            interview.encode(self.lex), (EXAMPLE / "glossary.json").read_bytes()
        )
        proof = rt.proof_file(rt.SCOPE, self.lex, self.trace["records"])
        self.assertEqual(proof.encode(), (EXAMPLE / "Equivalence.lean").read_bytes())
        self.assertEqual(book.render(self.lex, self.trace), self.doc)
        self.assertEqual(
            interview.encode(self.trace), (EXAMPLE / "trace.json").read_bytes()
        )
        for key, name in [
            ("source", "Design.lean"),
            ("glossary", "glossary.json"),
            ("proof", "Equivalence.lean"),
            ("markdown", "guide.md"),
        ]:
            self.assertEqual(
                self.trace[key + "_sha256"],
                interview.digest((EXAMPLE / name).read_bytes()),
            )

    def test_detect_printed_boundary_edge_table_and_overview_mutations(self):
        for left, right in [
            ("3回未満なら", "3回以下なら"),
            ("|はい| Q2", "|いいえ| Q2"),
            ("| 2 | はい |", "| 3 | はい |"),
            ("S1 --> RR01", "S1 --> RR02"),
        ]:
            changed = self.doc.replace(left, right)
            self.assertNotEqual(changed, self.doc)
            with self.subTest(left=left), self.assertRaises(ValueError):
                book.check_text(changed, self.lex, self.trace)

    def test_each_terminal_edge_has_one_row_even_when_outcomes_repeat(self):
        coverage = book.check_text(self.doc, self.lex, self.trace)
        self.assertEqual(
            coverage["canRetry"], {"decisions": 2, "paths": 3, "max_depth": 2}
        )
        self.assertEqual(
            self.trace["records"]["canRetry"]["path_coverage"], coverage["canRetry"]
        )
        stop = "| 一時的な失敗＝いいえ | 再試行しない |"
        limit = "| 一時的な失敗＝はい、再試行回数が3回以上 | 再試行しない |"
        for before, after in [
            (stop + "\n", ""),
            (stop, stop + "\n" + stop),
            (stop, limit),  # same result and row count, different terminal edge
            (limit, "| 一時的な失敗＝はい | 再試行しない |"),
            (limit, "| 再試行回数が3回以上 | 再試行しない |"),
            (stop, stop.replace("いいえ", "いいえ、再試行回数が3回以上")),
            (stop, stop.replace("いいえ", "はい")),
            (limit, limit.replace("3回以上", "3回を超える")),
            (limit, limit.replace("3回", "3秒")),
            (limit, limit.replace("3回", "4回")),
            (limit, limit.replace("再試行しない", "再試行する")),
        ]:
            with self.subTest(before=before, after=after):
                self.assertEqual(self.doc.count(before), 1)
                with self.assertRaises(ValueError):
                    book.check_text(
                        self.doc.replace(before, after), self.lex, self.trace
                    )

    def test_bad_path_renderer_is_rejected_before_publication(self):
        render_table = book.path_table

        def wrong_boundary(rows, spec):
            return render_table(rows, spec).replace("3回未満", "3回以下")

        with (
            patch.object(book, "path_table", side_effect=wrong_boundary),
            self.assertRaisesRegex(ValueError, "早見表の比較条件"),
        ):
            book.render(self.lex, self.trace)

    def test_complementary_comparisons_and_numeric_codes(self):
        negatives = ["以上", "を超える", "未満", "以下", "と等しくない"]
        for (word, answers), negative in zip(RELATIONS, negatives, strict=True):
            spec = numeric("R02", word, answers)
            spec["inputs"].append(
                {"name": "bound", "type": "Nat", "label": "上限", "unit": "個"}
            )
            for rhs in ("2個", "上限"):
                with self.subTest(word=word, rhs=rhs):
                    rows = cnl.parse([spec["sentences"][0].replace("2個", rhs)], spec)
                    table = book.path_table(rows, spec)
                    self.assertIn(f"| 数量が{rhs}{word} | 出荷する |", table)
                    self.assertIn(f"| 数量が{rhs}{negative} | 保留する |", table)
                    head = "\n\n".join(
                        [
                            book.PATH_TITLE,
                            book.PATH_NOTE,
                            table,
                            book.mermaid(book.diagram(rows, spec)),
                        ]
                    )
                    self.assertEqual(book.check_paths(head, rows, spec)["paths"], 2)
                    with self.assertRaises(ValueError):
                        book.check_paths(head.replace(rhs, "9個"), rows, spec)

    def test_miswired_renderer_does_not_agree_with_itself(self):
        draw = book.diagram

        def flipped(rows, spec):
            return (
                draw(rows, spec)
                .replace("はい", "TEMP")
                .replace("いいえ", "はい")
                .replace("TEMP", "いいえ")
            )

        with (
            patch.object(book, "diagram", side_effect=flipped),
            self.assertRaisesRegex(ValueError, "図と判定文"),
        ):
            book.render(self.lex, self.trace)

    def test_walk_actual_mermaid_edges_without_the_graph_renderer(self):
        # Read the printed Mermaid graph independently of diagram() and cnl.run().
        q = re.findall(r'  (Q\d+)\("(\d+)　([^"]+?)か"\)', self.doc)
        self.assertEqual([n for n, _, _ in q], ["Q1", "Q2"])
        self.assertIn("3回未満", q[1][2])
        edges = {
            (a, b): c
            for a, b, c in re.findall(
                r"  (Q\d+) -->\|(はい|いいえ)\| ([QA]\d+)", self.doc
            )
        }
        results = dict(re.findall(r'  (A\d+)\["([^"]+)"\]', self.doc))
        for times in range(8):
            for temporary in (False, True):
                node = edges["Q1", "はい" if temporary else "いいえ"]
                if node == "Q2":
                    node = edges[node, "はい" if times < 3 else "いいえ"]
                self.assertEqual(
                    results[node],
                    "再試行する" if temporary and times <= 2 else "再試行しない",
                )


def have_lean():
    if not (shutil.which("lean") and shutil.which("elan")):
        return False
    return (
        kernel.TOOLCHAIN
        in subprocess.run(
            ["elan", "toolchain", "list"], capture_output=True, text=True, check=True
        ).stdout.split()
    )


@unittest.skipUnless(
    have_lean(), "Lean integration requires the installed pinned toolchain"
)
class LeanIntegrationTests(unittest.TestCase):
    def test_build_check_revise_and_detect_edit(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d)
            draft = path / "request.json"
            old = path / "v1"
            new = path / "v2"
            p = demo()
            p["request"] = "PRIVATE_REQUEST_7"
            p["questions"][0]["answer"] = "PRIVATE_ANSWER_4"
            grill.save_private(draft, p)
            _, _, tag = interview.review(p)
            code, _, err = cli("build", draft, "--confirmed", tag, "--out", old)
            self.assertEqual(code, 0, err)
            for f in old.iterdir():
                self.assertEqual(f.read_bytes(), (EXAMPLE / f.name).read_bytes())
                self.assertNotIn(b"PRIVATE_", f.read_bytes())
            changed = path / "change.json"
            self.assertEqual(
                cli("revise", old, "--request", "4回に変更", "--out", changed)[0], 0
            )
            next_plan = interview.read_json(changed)
            self.assertEqual(next_plan["rules"], p["rules"])
            self.assertIsNone(next_plan["questions"][0]["answer"])
            next_plan.update(
                rules=alternate()["rules"], questions=alternate()["questions"]
            )
            changed.write_bytes(interview.encode(next_plan))
            code, review, err = cli("review", changed, "--against", old)
            self.assertEqual(code, 0, err)
            self.assertIn("再試行しない（false）→ 再試行する（true）", review)
            new_tag = interview.review(next_plan)[2]
            self.assertNotEqual(new_tag, tag)
            code, _, err = cli(
                "build", changed, "--confirmed", new_tag, "--out", new, "--against", old
            )
            self.assertEqual(code, 0, err)
            self.assertIn("4回未満", (new / "guide.md").read_text(encoding="utf8"))
            self.assertIn("3回未満", (old / "guide.md").read_text(encoding="utf8"))
            (new / "guide.md").write_text("誤った説明", encoding="utf8")
            code, _, err = cli("check", new)
            self.assertEqual(code, 1)
            self.assertIn("guide.md", err)

    def test_all_comparisons_one_binder_and_numeric_codes(self):
        p = demo()
        p["rules"] += [
            numeric("R0" + str(n), word, answers)
            for n, (word, answers) in enumerate(RELATIONS, 2)
        ]
        lex, graphs, _ = interview.review(p)
        _, _, trace = grill.make_bundle(rt.compile_lean(lex, graphs), lex, graphs)
        self.assertEqual(len(trace["proof_axioms"]), 6)
        self.assertTrue(all(not deps for deps in trace["proof_axioms"].values()))
        self.assertEqual(
            trace["records"]["limitR06"]["examples"],
            [((1,), "0"), ((2,), "2"), ((3,), "0")],
        )

    def test_source_drives_reconstruction_and_disagreements_stop(self):
        lex, graphs, _ = interview.review(demo())
        changed = rt.compile_lean(lex, graphs).replace(b"< 3", b"< 4")
        with self.assertRaisesRegex(ValueError, "期待値"):
            rt.verify(changed, lex)
        with self.assertRaisesRegex(ValueError, "確認済み"):
            rt.verify(changed, lex, graphs)
        new_lex = interview.review(alternate())[0]
        files, _, _ = grill.make_bundle(changed, new_lex)
        self.assertIn("4回未満", files["guide.md"].decode())
        self.assertNotIn("3回未満", files["guide.md"].decode())

    def test_proof_rejects_a_changed_document_predicate(self):
        with tempfile.TemporaryDirectory() as d:
            work = Path(d)
            shutil.copyfile(EXAMPLE / "Design.lean", work / "Design.lean")
            kernel.lean(work, "-o", "Design.olean", "Design.lean")
            lines = (EXAMPLE / "Equivalence.lean").read_text(encoding="utf8")
            (work / "Wrong.lean").write_text(
                lines.replace("retried < 3", "retried ≤ 3"), encoding="utf8"
            )
            with self.assertRaisesRegex(ValueError, "Lean failed"):
                kernel.lean(work, "Wrong.lean")

    @unittest.skipUnless(
        os.getenv("FACTORY_LOOPGUARDS"), "optional downstream LeanRein fixture"
    )
    def test_pinned_loopguards(self):
        src = Path(os.environ["FACTORY_LOOPGUARDS"]).read_bytes()
        self.assertEqual(interview.digest(src), loops.SOURCE)
        files, _, trace = grill.make_bundle(src)
        self.assertEqual(trace["revision"], loops.PIN)
        self.assertEqual(
            trace["summary"],
            {
                "rules": 4,
                "examples": 17,
                "comparisons": 2500,
                "translated_theorems": 9,
                "included": 17,
                "declarations": 23,
            },
        )
        self.assertEqual(len(trace["proof_axioms"]), 4)
        self.assertIn(b"runRetryTrace", files["guide.md"])


if __name__ == "__main__":
    unittest.main()
