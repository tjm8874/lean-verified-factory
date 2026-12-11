"""Self-tests for lean-verified-factory deterministic gate scripts."""
from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent.parent / "scripts"
sys.path.insert(0, str(SCRIPTS_DIR))

import abba_gate  # noqa: E402
import batch_io  # noqa: E402
import check_hygiene  # noqa: E402
import check_immutable_core  # noqa: E402
import check_lean_axioms  # noqa: E402
import check_lean_independent  # noqa: E402
import check_lean_spec_faithfulness  # noqa: E402
import check_ssot_codegen  # noqa: E402
import check_theorem_locks  # noqa: E402
import cuda_next  # noqa: E402
import eval_agent_efficiency  # noqa: E402
import guard_mutation_test  # noqa: E402
import measure_lean_coverage  # noqa: E402


class TestFactoryTools(unittest.TestCase):
    def test_hygiene_detects_local_path_and_allows_clean(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "draft.md"
            p.write_text("Clean public documentation.\n", encoding="utf-8")
            self.assertEqual(check_hygiene.scan_path(p, 512, []), [])

            p.write_text("Leaked path: /Users/" + "alice/secret.txt\n", encoding="utf-8")  # hygiene:allow
            findings = check_hygiene.scan_path(p, 512, [])
            self.assertEqual(len(findings), 1)
            self.assertEqual(findings[0]["rule"], "local_home_path")

    def test_immutable_core_blocks_protected_files(self) -> None:
        hits = check_immutable_core.match_protected(
            ["src/main.rs", "spec/Core/Axioms.lean", "ci/gate.py"],
            check_immutable_core.DEFAULT_PROTECTED,
        )
        self.assertEqual(hits, ["spec/Core/Axioms.lean", "ci/gate.py"])

    def test_lean_axiom_audit_ignores_comments_and_catches_real_sorry(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "Axioms.lean").write_text(
                "-- sorry in comment is fine\naxiom approved_hw_bound : True\n",
                encoding="utf-8",
            )
            (root / "Proof.lean").write_text(
                "/- block comment sorry -/\ntheorem ok : True := trivial\n",
                encoding="utf-8",
            )
            res = check_lean_axioms.audit_lean_dir(root, {"Axioms.lean"}, allow_native_decide=False)
            self.assertEqual(res["status"], "PASS")

            (root / "Bad.lean").write_text(
                "axiom sneak : True\ntheorem broken : False := by sorry\n",
                encoding="utf-8",
            )
            res2 = check_lean_axioms.audit_lean_dir(root, {"Axioms.lean"}, allow_native_decide=False)
            self.assertEqual(res2["status"], "FAIL")
            rules = {f["rule"] for f in res2["findings"]}
            self.assertIn("unapproved_axiom", rules)
            self.assertIn("sorry_or_admit", rules)

    def test_abba_gate_higher_and_lower(self) -> None:
        res_hi = abba_gate.evaluate_abba([100.0, 102.0], [110.0, 112.0], True, min_gain_pct=5.0, max_regression_pct=1.0)
        self.assertEqual(res_hi["status"], "PASS")
        self.assertGreater(res_hi["gain_pct"], 9.0)

        res_reg = abba_gate.evaluate_abba([1.0, 1.0], [1.2, 1.2], False, min_gain_pct=0.0, max_regression_pct=1.0)
        self.assertEqual(res_reg["status"], "FAIL")

    def test_eval_agent_efficiency(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            log = Path(td) / "transcript.jsonl"
            rows = [
                {"type": "USER_INPUT", "created_at": "2026-12-07T00:00:00Z"},
                {"type": "PLANNER_RESPONSE", "model": "m1", "created_at": "2026-12-07T00:00:01Z", "output_tokens": 100, "tool_calls": [{"name": "read_file"}]},
                {"type": "GENERIC", "created_at": "2026-12-07T00:00:11Z"},
                {"type": "PLANNER_RESPONSE", "model": "m1", "created_at": "2026-12-07T00:00:12Z", "output_tokens": 200, "tool_calls": [{"name": "edit_file"}]},
                {"type": "GENERIC", "created_at": "2026-12-07T00:00:22Z"},
            ]
            log.write_text("\n".join(json.dumps(r) for r in rows) + "\n", encoding="utf-8")
            rep = eval_agent_efficiency.analyze_transcript(log)
            self.assertEqual(rep["total_planner_turns"], 2)
            self.assertEqual(rep["user_inputs"], 1)
            self.assertEqual(rep["by_model"]["m1"]["read_only_pct"], 50.0)
            self.assertEqual(rep["by_model"]["m1"]["edit_density"], 0.5)

    def test_batch_io_slice_numbers_lines_across_files(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            a = Path(td) / "a.rs"
            b = Path(td) / "b.rs"
            a.write_text("\n".join(f"line_{i}" for i in range(1, 11)) + "\n", encoding="utf-8")
            b.write_text("alpha\nbeta\ngamma\n", encoding="utf-8")
            out = batch_io.slice_files([f"{a}:2-3,8-9", f"{b}:2-3"])
            self.assertIn("2 | line_2", out)
            self.assertIn("9 | line_9", out)
            self.assertNotIn("line_5", out)
            self.assertIn("2 | beta", out)

    def test_batch_io_patch_atomic_rollback_and_crlf_preservation(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            f1 = Path(td) / "one.ts"
            f2 = Path(td) / "two.ts"
            orig1 = "const x = 1;\r\nconst y = 2;\r\n"
            orig2 = "function run(a) { return a; }\n"
            f1.write_bytes(orig1.encode("utf-8"))
            f2.write_bytes(orig2.encode("utf-8"))

            # Second file fails uniqueness check -> f1 MUST remain byte-for-byte untouched!
            bad_spec = [
                {"path": str(f1), "replacements": [{"old": "const x = 1;", "new": "const x = 10;", "count": 1}]},
                {"path": str(f2), "replacements": [{"old": "nonexistent()", "new": "noop()", "count": 1}]},
            ]
            res_fail = batch_io.apply_atomic_patch(bad_spec)
            self.assertEqual(res_fail["status"], "FAIL")
            self.assertEqual(f1.read_bytes(), orig1.encode("utf-8"))
            self.assertEqual(f2.read_bytes(), orig2.encode("utf-8"))

            # Dry-run produces diff without modifying disk
            good_spec = [
                {"path": str(f1), "replacements": [{"old": "const x = 1;", "new": "const x = 10;", "count": 1}]},
                {"path": str(f2), "replacements": [{"old": "run(a)", "new": "run(b)", "count": 1}]},
            ]
            res_dry = batch_io.apply_atomic_patch(good_spec, dry_run=True)
            self.assertEqual(res_dry["status"], "PASS")
            self.assertIn("-const x = 1;", res_dry["diff"])
            self.assertEqual(f1.read_bytes(), orig1.encode("utf-8"))

            # Actual apply modifies both atomically and preserves CRLF in f1
            res_ok = batch_io.apply_atomic_patch(good_spec, dry_run=False)
            self.assertEqual(res_ok["status"], "PASS")
            self.assertEqual(res_ok["files_modified"], 2)
            self.assertEqual(f1.read_bytes(), b"const x = 10;\r\nconst y = 2;\r\n")
            self.assertEqual(f2.read_bytes(), b"function run(b) { return a; }\n")

    def test_cuda_next_scan_prescribe_verify_and_plateau(self) -> None:
        import argparse
        import sqlite3

        with tempfile.TemporaryDirectory() as td:
            db = Path(td) / "trace.sqlite"
            res_txt = Path(td) / "res.txt"
            sass_txt = Path(td) / "sass.txt"
            ledger_p = Path(td) / "ledger.json"

            conn = sqlite3.connect(str(db))
            conn.execute("CREATE TABLE StringIds (id INTEGER PRIMARY KEY, value TEXT)")
            conn.execute(
                """CREATE TABLE CUPTI_ACTIVITY_KIND_KERNEL (
                    demangledName INTEGER, start INTEGER, end INTEGER,
                    registersPerThread INTEGER, staticSharedMemory INTEGER, dynamicSharedMemory INTEGER,
                    gridX INTEGER, gridY INTEGER, gridZ INTEGER,
                    blockX INTEGER, blockY INTEGER, blockZ INTEGER,
                    streamId INTEGER, graphId INTEGER
                )"""
            )
            conn.execute("CREATE TABLE CUPTI_ACTIVITY_KIND_MEMSET (bytes INTEGER, start INTEGER, end INTEGER)")
            conn.executemany(
                "INSERT INTO StringIds VALUES (?, ?)",
                [(1, "void q4_cliff_gemm(float*)"), (2, "void micro_rms(float*)"), (3, "void micro_rope(float*)")],
            )
            t = 1_000_000
            for _ in range(10):
                # 66 KiB dynamic SMEM (> 64 KiB cliff!) + 75 CTAs on 70-SM 5070 Ti (1.07 wave tail!) + plain HMMA
                conn.execute("INSERT INTO CUPTI_ACTIVITY_KIND_KERNEL VALUES (1, ?, ?, 96, 0, 67584, 75, 1, 1, 128, 1, 1, 7, 1)", (t, t + 80_000))
                t += 82_000
                # Back-to-back <10 us micro-kernels with 3 us launch gap
                conn.execute("INSERT INTO CUPTI_ACTIVITY_KIND_KERNEL VALUES (2, ?, ?, 32, 0, 0, 32, 1, 1, 128, 1, 1, 7, 1)", (t, t + 4_000))
                t += 7_000
                conn.execute("INSERT INTO CUPTI_ACTIVITY_KIND_KERNEL VALUES (3, ?, ?, 32, 0, 0, 32, 1, 1, 128, 1, 1, 7, 1)", (t, t + 4_000))
                t += 7_000
                conn.execute("INSERT INTO CUPTI_ACTIVITY_KIND_MEMSET VALUES (65536, ?, ?)", (t, t + 3_000))
                t += 5_000
            conn.commit()
            conn.close()

            res_txt.write_text("Function q4_cliff_gemm:\nREG:96 STACK:0 SHARED:0\n", encoding="utf-8")
            sass_txt.write_text(
                "\t\tFunction : q4_cliff_gemm\n\t/*0010*/ HMMA.16816.F32 R8, R4, R6, R8 ;\n",
                encoding="utf-8",
            )

            rc = cuda_next.cmd_scan(argparse.Namespace(
                sqlite=str(db), binary=None, sass_file=str(sass_txt), res_file=str(res_txt),
                gpu="rtx_5070_ti", steps=10, plateau_limit=2, ledger=str(ledger_p), json=True,
            ))
            self.assertEqual(rc, 0)
            led = json.loads(ledger_p.read_text(encoding="utf-8"))
            cats = {it["category"] for it in led["items"]}
            self.assertIn("GEFORCE_HALF_RATE_PLAIN_MMA", cats)
            self.assertIn("SM120_64KB_SMEM_CLIFF", cats)
            self.assertIn("MICRO_KERNEL_FUSION_OR_PDL", cats)
            self.assertIn("REPEATED_MEMSET_IN_HOT_PATH", cats)
            self.assertIn("WAVE_QUANTIZATION_TAIL", cats)

            # Pop #1 item -> verify KEEP -> pop #2 & #3 -> verify 2 consecutive noise rejections -> STOP_PLATEAU_REACHED!
            state1, it1 = cuda_next.pick_next_item(led)
            self.assertEqual(state1, "ACTION_REQUIRED")
            self.assertIsNotNone(it1)
            cuda_next.cmd_next(argparse.Namespace(ledger=str(ledger_p), json=True))
            cuda_next.cmd_verify(argparse.Namespace(
                ledger=str(ledger_p), item_id=None, parity_cmd=None, cmd_a=None, cmd_b=None,
                pairs=3, metric_regex=None, samples_a="200,201,200", samples_b="220,221,220",
                higher_is_better=True, min_gain_pct=1.0, max_regression_pct=0.5, json=True,
            ))

            # Two consecutive noise results hit plateau_limit=2
            for _ in range(2):
                cuda_next.cmd_next(argparse.Namespace(ledger=str(ledger_p), json=True))
                cuda_next.cmd_verify(argparse.Namespace(
                    ledger=str(ledger_p), item_id=None, parity_cmd=None, cmd_a=None, cmd_b=None,
                    pairs=3, metric_regex=None, samples_a="220,220,220", samples_b="220.2,220.1,220.0",
                    higher_is_better=True, min_gain_pct=1.0, max_regression_pct=0.5, json=True,
                ))

            led_after = json.loads(ledger_p.read_text(encoding="utf-8"))
            state_end, it_end = cuda_next.pick_next_item(led_after)
            self.assertEqual(state_end, "STOP_PLATEAU_REACHED")
            self.assertIsNone(it_end)

    def test_cuda_next_ncu_skips_saturated_top_ms_and_ranks_by_pure_slack(self) -> None:
        import argparse
        import sqlite3

        with tempfile.TemporaryDirectory() as td:
            db = Path(td) / "trace.sqlite"
            ncu_csv = Path(td) / "ncu.csv"
            ledger_p = Path(td) / "ledger.json"

            conn = sqlite3.connect(str(db))
            conn.execute("CREATE TABLE StringIds (id INTEGER PRIMARY KEY, value TEXT)")
            conn.execute(
                """CREATE TABLE CUPTI_ACTIVITY_KIND_KERNEL (
                    demangledName INTEGER, start INTEGER, end INTEGER,
                    registersPerThread INTEGER, staticSharedMemory INTEGER, dynamicSharedMemory INTEGER,
                    gridX INTEGER, gridY INTEGER, gridZ INTEGER,
                    blockX INTEGER, blockY INTEGER, blockZ INTEGER,
                    streamId INTEGER, graphId INTEGER
                )"""
            )
            conn.executemany(
                "INSERT INTO StringIds VALUES (?, ?)",
                [
                    (1, "void saturated_moe_gemm(float*)"),   # #1 in Nsys ms (100 us/step), eta=0.92 -> SKIP!
                    (2, "void mid_attn_kernel(float*)"),      # #2 in Nsys ms (50 us/step), eta=0.70 -> Slack = 15 us
                    (3, "void low_eta_qsa_kernel(float*)"),   # #3 in Nsys ms (40 us/step), eta=0.15 -> Slack = 34 us (#1!)
                ],
            )
            # Single clean step (gaps > 50 us so no micro-pair edges are synthesized)
            conn.execute("INSERT INTO CUPTI_ACTIVITY_KIND_KERNEL VALUES (1, 1000000, 1100000, 64, 0, 16384, 82, 1, 1, 128, 1, 1, 1, 1)")
            conn.execute("INSERT INTO CUPTI_ACTIVITY_KIND_KERNEL VALUES (2, 1200000, 1250000, 64, 0, 16384, 82, 1, 1, 128, 1, 1, 1, 1)")
            conn.execute("INSERT INTO CUPTI_ACTIVITY_KIND_KERNEL VALUES (3, 1400000, 1440000, 64, 0, 16384, 82, 1, 1, 128, 1, 1, 1, 1)")
            conn.commit()
            conn.close()

            ncu_csv.write_text(
                "Kernel Name,Metric Name,Metric Value\n"
                "void saturated_moe_gemm(float*),dram__throughput.avg.pct_of_peak_sustained_elapsed,92.0\n"
                "void mid_attn_kernel(float*),sm__pipe_tensor_cycles_active.avg.pct_of_peak_sustained_active,70.0\n"
                "void low_eta_qsa_kernel(float*),dram__throughput.avg.pct_of_peak_sustained_elapsed,15.0\n",
                encoding="utf-8",
            )

            rc = cuda_next.cmd_scan(argparse.Namespace(
                sqlite=str(db), binary=None, sass_file=None, res_file=None,
                ncu_csv=str(ncu_csv), saturation_pct=85.0,
                gpu="rtx_pro_4500", steps=1, plateau_limit=3, ledger=str(ledger_p), json=True,
            ))
            self.assertEqual(rc, 0)
            led = json.loads(ledger_p.read_text(encoding="utf-8"))

            # 1. Top-ms kernel (100 us) at 92% utilization MUST be auto-skipped!
            skipped_names = [s["target"] for s in led["saturated_skipped"]]
            self.assertEqual(skipped_names, ["saturated_moe_gemm"])
            item_targets = [it["target"] for it in led["items"]]
            self.assertNotIn("saturated_moe_gemm", item_targets)

            # 2. #3 in Nsys ms (40 us, eta=0.15 -> Slack=34 us) MUST rank BEFORE #2 in Nsys ms (50 us, eta=0.70 -> Slack=15 us)!
            self.assertEqual(led["items"][0]["target"], "low_eta_qsa_kernel")
            self.assertAlmostEqual(led["items"][0]["est_save_us_per_step"], 34.0, places=1)
            self.assertEqual(led["items"][1]["target"], "mid_attn_kernel")
            self.assertAlmostEqual(led["items"][1]["est_save_us_per_step"], 15.0, places=1)

    def test_cuda_next_v040_field_feedback_rules(self) -> None:
        import argparse
        import sqlite3

        with tempfile.TemporaryDirectory() as td:
            db = Path(td) / "trace.sqlite"
            res_txt = Path(td) / "res.txt"
            sass_txt = Path(td) / "sass.txt"
            ledger_p = Path(td) / "ledger.json"

            conn = sqlite3.connect(str(db))
            conn.execute("CREATE TABLE StringIds (id INTEGER PRIMARY KEY, value TEXT)")
            conn.execute(
                """CREATE TABLE CUPTI_ACTIVITY_KIND_KERNEL (
                    demangledName INTEGER, start INTEGER, end INTEGER,
                    registersPerThread INTEGER, staticSharedMemory INTEGER, dynamicSharedMemory INTEGER,
                    gridX INTEGER, gridY INTEGER, gridZ INTEGER,
                    blockX INTEGER, blockY INTEGER, blockZ INTEGER,
                    streamId INTEGER, graphId INTEGER
                )"""
            )
            conn.execute("CREATE TABLE CUPTI_ACTIVITY_KIND_MEMCPY (copyKind INTEGER, bytes INTEGER, start INTEGER, end INTEGER)")
            conn.execute("CREATE TABLE CUPTI_ACTIVITY_KIND_MEMSET (bytes INTEGER, start INTEGER, end INTEGER)")
            conn.executemany(
                "INSERT INTO StringIds VALUES (?, ?)",
                [
                    (1, "void flist_moe_decode(float*)"),       # Bimodal VRAM (20 us) vs HostPinned spill (220 us)!
                    (2, "void pdl_norm(float*)"),               # Already has GRIDDEPCONTROL
                    (3, "void pdl_hc_inj(float*)"),             # Already has GRIDDEPCONTROL
                    (4, "void nonpdl_pre(float*)"),             # True non-PDL micro edge
                    (5, "void nonpdl_post(float*)"),            # True non-PDL micro edge
                    (6, "void q4_bq_gemv_stream(float*)"),      # Weight-streaming B=1 SIMT GEMV >64KB -> P2_MEDIUM
                    (7, "void q4_tc_gemm(float*)"),             # TC MMA GEMM >64KB -> P1_HIGH
                ],
            )

            # Startup noise BEFORE first CUDA Graph launch (t < 10_000_000): 25 GB HtoD + 50 memsets -> MUST be clipped out!
            conn.execute("INSERT INTO CUPTI_ACTIVITY_KIND_MEMCPY VALUES (1, 2500000000, 100000, 5000000)")
            for i in range(50):
                conn.execute("INSERT INTO CUPTI_ACTIVITY_KIND_MEMSET VALUES (1048576, ?, ?)", (5100000 + i * 5000, 5103000 + i * 5000))

            # Steady-state CUDA Graph replay (graphId = 1, t >= 10_000_000)
            t = 10_000_000
            for step in range(8):
                # 3 resident launches (20 us) + 1 spilled launch (220 us = 11x slower!) per step
                for sub in range(4):
                    dur = 220_000 if sub == 3 else 20_000
                    conn.execute("INSERT INTO CUPTI_ACTIVITY_KIND_KERNEL VALUES (1, ?, ?, 64, 0, 16384, 70, 1, 1, 128, 1, 1, 7, 1)", (t, t + dur))
                    t += dur + 60_000
                # Already-PDL micro pair (4 us each, 3 us gap)
                conn.execute("INSERT INTO CUPTI_ACTIVITY_KIND_KERNEL VALUES (2, ?, ?, 32, 0, 0, 70, 1, 1, 128, 1, 1, 7, 1)", (t, t + 4_000))
                t += 7_000
                conn.execute("INSERT INTO CUPTI_ACTIVITY_KIND_KERNEL VALUES (3, ?, ?, 32, 0, 0, 70, 1, 1, 128, 1, 1, 7, 1)", (t, t + 4_000))
                t += 70_000
                # Non-PDL micro pair (4 us each, 3 us gap)
                conn.execute("INSERT INTO CUPTI_ACTIVITY_KIND_KERNEL VALUES (4, ?, ?, 32, 0, 0, 70, 1, 1, 128, 1, 1, 7, 1)", (t, t + 4_000))
                t += 7_000
                conn.execute("INSERT INTO CUPTI_ACTIVITY_KIND_KERNEL VALUES (5, ?, ?, 32, 0, 0, 70, 1, 1, 128, 1, 1, 7, 1)", (t, t + 4_000))
                t += 70_000
                # Both >64 KiB SMEM (67584 B), one is streaming SIMT GEMV, one is TC MMA GEMM
                conn.execute("INSERT INTO CUPTI_ACTIVITY_KIND_KERNEL VALUES (6, ?, ?, 96, 0, 67584, 70, 1, 1, 128, 1, 1, 7, 1)", (t, t + 50_000))
                t += 110_000
                conn.execute("INSERT INTO CUPTI_ACTIVITY_KIND_KERNEL VALUES (7, ?, ?, 96, 0, 67584, 70, 1, 1, 128, 1, 1, 7, 1)", (t, t + 50_000))
                t += 110_000
            conn.commit()
            conn.close()

            res_txt.write_text(
                "Function pdl_norm:\nREG:32 STACK:0 SHARED:0\n"
                "Function pdl_hc_inj:\nREG:32 STACK:0 SHARED:0\n"
                "Function nonpdl_pre:\nREG:32 STACK:0 SHARED:0\n"
                "Function nonpdl_post:\nREG:32 STACK:0 SHARED:0\n"
                "Function q4_bq_gemv_stream:\nREG:96 STACK:0 SHARED:0\n"
                "Function q4_tc_gemm:\nREG:96 STACK:0 SHARED:0\n",
                encoding="utf-8",
            )
            sass_txt.write_text(
                "\t\tFunction : pdl_norm\n\t/*0010*/ GRIDDEPCONTROL.LAUNCH_DEPENDENTS ;\n"
                "\t\tFunction : pdl_hc_inj\n\t/*0010*/ GRIDDEPCONTROL.WAIT ;\n"
                "\t\tFunction : nonpdl_pre\n\t/*0010*/ FADD R0, R1, R2 ;\n"
                "\t\tFunction : nonpdl_post\n\t/*0010*/ FADD R0, R1, R2 ;\n"
                "\t\tFunction : q4_bq_gemv_stream\n\t/*0010*/ FFMA R4, R2, R3, R4 ;\n"
                "\t\tFunction : q4_tc_gemm\n\t/*0010*/ OMMA.16832.F32.MX R8, R4, R6, R8 ;\n",
                encoding="utf-8",
            )

            rc = cuda_next.cmd_scan(argparse.Namespace(
                sqlite=str(db), binary=None, sass_file=str(sass_txt), res_file=str(res_txt),
                ncu_csv=None, saturation_pct=85.0, start_ns=None, end_ns=None, no_steady_state_auto=False,
                gpu="rtx_pro_4500", steps=8, plateau_limit=3, ledger=str(ledger_p), json=True,
            ))
            self.assertEqual(rc, 0)
            led = json.loads(ledger_p.read_text(encoding="utf-8"))
            self.assertTrue(led["auto_window_applied"])

            # Feedback #4: HostPinned/PCIe bimodal spill MUST be #1 P0_BLOCKER!
            self.assertEqual(led["items"][0]["tier"], "P0_BLOCKER")
            self.assertEqual(led["items"][0]["category"], "HOST_PINNED_PCIE_SPILL_OUTLIER")
            self.assertEqual(led["items"][0]["target"], "flist_moe_decode")

            # Feedback #2: Startup memsets/HtoD before graph replay MUST NOT trigger REPEATED_MEMSET!
            cats = {it["category"] for it in led["items"]}
            self.assertNotIn("REPEATED_MEMSET_IN_HOT_PATH", cats)

            # Feedback #1: Already-PDL pair filtered out, true non-PDL pair retained!
            fusion_targets = [it["target"] for it in led["items"] if it["category"] == "MICRO_KERNEL_FUSION_OR_PDL"]
            self.assertIn("nonpdl_pre -> nonpdl_post", fusion_targets)
            self.assertNotIn("pdl_norm -> pdl_hc_inj", fusion_targets)

            # Feedback #3: TC GEMM stays P1_HIGH SM120_64KB_SMEM_CLIFF; streaming GEMV demoted to P2_MEDIUM!
            by_target = {it["target"]: it for it in led["items"] if "64KB_SMEM_CLIFF" in it["category"]}
            self.assertEqual(by_target["q4_tc_gemm"]["tier"], "P1_HIGH")
            self.assertEqual(by_target["q4_bq_gemv_stream"]["tier"], "P2_MEDIUM")
            self.assertEqual(by_target["q4_bq_gemv_stream"]["category"], "SM120_64KB_SMEM_CLIFF_STREAMING_GEMV")

    def test_cuda_next_v050_structural_graph_and_source_anchored_precision_gates(self) -> None:
        import argparse
        import sqlite3
        import struct

        # 1. Direct unit check on `NVFP4 -> FP8` & `NVFP4 -> BF16` upcast gates anchored to NVFP4 origin
        g_fp4_to_fp8 = cuda_next.derive_precision_gate("nvfp4", "nvfp4", "fp8")
        self.assertEqual(g_fp4_to_fp8["reference_precision"], "nvfp4")
        self.assertEqual(g_fp4_to_fp8["max_kld_delta"], 0.0005)
        g_fp4_to_bf16 = cuda_next.derive_precision_gate("nvfp4", "nvfp4", "bf16")
        self.assertEqual(g_fp4_to_bf16["reference_precision"], "nvfp4")
        self.assertEqual(g_fp4_to_bf16["max_kld_delta"], 0.0)
        self.assertEqual(g_fp4_to_bf16["track"], "LOSSLESS_0ULP")

        with tempfile.TemporaryDirectory() as td:
            wdir = Path(td) / "weights"
            wdir.mkdir()
            # Real safetensors binary header + hf_quant_config.json
            (wdir / "hf_quant_config.json").write_text(
                json.dumps({
                    "quantization": {
                        "quant_algo": "NVFP4",
                        "modules_to_not_convert": ["model.layers.0.self_attn", "model.layers.0.linear_attn"],
                    }
                }),
                encoding="utf-8",
            )
            st_hdr = json.dumps({
                "model.layers.0.mlp.experts.0.weight_scale_2": {"dtype": "F8_E4M3", "shape": [64, 64], "data_offsets": [0, 0]},
                "model.ngram_table.weight": {"dtype": "F8_E4M3", "shape": [1024, 128], "data_offsets": [0, 0]},
                "model.layers.0.self_attn.q_proj.weight": {"dtype": "BF16", "shape": [128, 128], "data_offsets": [0, 0]},
            }).encode("utf-8")
            (wdir / "model-00001-of-00001.safetensors").write_bytes(struct.pack("<Q", len(st_hdr)) + st_hdr)

            db = Path(td) / "trace.sqlite"
            ncu_csv = Path(td) / "ncu.csv"
            ledger_p = Path(td) / "ledger.json"

            conn = sqlite3.connect(str(db))
            conn.execute("CREATE TABLE StringIds (id INTEGER PRIMARY KEY, value TEXT)")
            conn.execute(
                """CREATE TABLE CUPTI_ACTIVITY_KIND_KERNEL (
                    demangledName INTEGER, start INTEGER, end INTEGER,
                    registersPerThread INTEGER, staticSharedMemory INTEGER, dynamicSharedMemory INTEGER,
                    gridX INTEGER, gridY INTEGER, gridZ INTEGER,
                    blockX INTEGER, blockY INTEGER, blockZ INTEGER,
                    streamId INTEGER, graphId INTEGER
                )"""
            )
            conn.executemany(
                "INSERT INTO StringIds VALUES (?, ?)",
                [
                    (1, "void moe_routed_fp8_gemm(float*)"),   # Source=NVFP4, Exec=FP8 (93% saturated!) -> Lossless restore to NVFP4!
                    (2, "void ple_engram_fp8_proj(float*)"),   # Source=FP8, Exec=FP8 (91% saturated!) -> Double-quant warning FP8->NVFP4
                    (3, "void qsa_attn_bf16_decode(float*)"),  # Source=BF16 (protected!), Exec=BF16 (90% saturated!) -> Tight KLD<=0.0020
                    (4, "void prequant_act_fp8(float*)"),      # Standalone conversion pass -> LOSSLESS_0ULP elimination
                ],
            )
            # Non-graphed loop (graphId = 0) with 8 us inter-kernel host-dispatch gaps across 4 steps (16 raw launches)
            t = 1_000_000
            for _ in range(4):
                for kid, dur in [(1, 100_000), (2, 60_000), (3, 80_000), (4, 15_000)]:
                    conn.execute("INSERT INTO CUPTI_ACTIVITY_KIND_KERNEL VALUES (?, ?, ?, 64, 0, 8192, 82, 1, 1, 128, 1, 1, 1, 0)", (kid, t, t + dur))
                    t += dur + 8_000
            conn.commit()
            conn.close()

            # Mark all 3 main kernels >= 90% saturated so intra-kernel tuning skips them, proving ceiling-shift still fires!
            ncu_csv.write_text(
                "Kernel Name,Metric Name,Metric Value\n"
                "void moe_routed_fp8_gemm(float*),sm__pipe_tensor_cycles_active.avg.pct_of_peak_sustained_active,93.0\n"
                "void ple_engram_fp8_proj(float*),dram__throughput.avg.pct_of_peak_sustained_elapsed,91.0\n"
                "void qsa_attn_bf16_decode(float*),dram__throughput.avg.pct_of_peak_sustained_elapsed,90.0\n",
                encoding="utf-8",
            )

            rc = cuda_next.cmd_scan(argparse.Namespace(
                sqlite=str(db), binary=None, sass_file=None, res_file=None,
                ncu_csv=str(ncu_csv), saturation_pct=85.0,
                start_ns=None, end_ns=None, no_steady_state_auto=False,
                weights_dir=str(wdir), source_precision=None, target_precision="nvfp4",
                gpu="rtx_pro_4500", steps=4, plateau_limit=3, ledger=str(ledger_p), json=True,
            ))
            self.assertEqual(rc, 0)
            led = json.loads(ledger_p.read_text(encoding="utf-8"))

            by_cat_tgt = {(it["category"], it["target"]): it for it in led["items"]}
            cats = {it["category"] for it in led["items"]}

            # A. Whole-loop CUDA Graph capture opportunity computed from non-graph trace
            self.assertIn("STRUCTURAL_CUDA_GRAPH_CAPTURE", cats)
            # B. Standalone conversion pass elimination detected
            self.assertIn(("STRUCTURAL_ELIMINATE_CONVERSION_PASS", "prequant_act_fp8"), by_cat_tgt)
            # C. Saturated MoE running in FP8 whose source is NVFP4 -> lossless 0-ULP restore!
            moe_it = by_cat_tgt[("SOURCE_NATIVE_PRECISION_RESTORE", "moe_routed_fp8_gemm")]
            self.assertEqual(moe_it["track"], "LOSSLESS_0ULP")
            self.assertEqual(moe_it["precision_gate"]["reference_precision"], "nvfp4")
            self.assertEqual(moe_it["precision_gate"]["max_kld_delta"], 0.0)

            # D. Saturated PLE whose source is FP8 -> double-quant warning + FP8 reference KLD<=0.0035
            ple_it = by_cat_tgt[("STRUCTURAL_PRECISION_SHIFT_TO_NVFP4", "ple_engram_fp8_proj")]
            self.assertTrue(ple_it["precision_gate"]["double_quant_warning"])
            self.assertEqual(ple_it["precision_gate"]["reference_precision"], "fp8")
            self.assertEqual(ple_it["precision_gate"]["max_kld_delta"], 0.0035)

            # E. Protected BF16 attention -> protected warning + 2.5x tighter KLD<=0.0020 vs BF16 master
            attn_it = by_cat_tgt[("STRUCTURAL_PRECISION_SHIFT_TO_NVFP4", "qsa_attn_bf16_decode")]
            self.assertTrue(attn_it["precision_gate"]["protected_warning"])
            self.assertEqual(attn_it["precision_gate"]["reference_precision"], "bf16")
            self.assertEqual(attn_it["precision_gate"]["max_kld_delta"], 0.0020)

            # F. Verify rejects precision shift if measured ΔKLD (0.0042) exceeds protected BF16 limit (0.0020)!
            rc_fail = cuda_next.cmd_verify(argparse.Namespace(
                ledger=str(ledger_p), item_id=attn_it["id"], parity_cmd=None, kld_delta=0.0042,
                cmd_a=None, cmd_b=None, pairs=3, metric_regex=None,
                samples_a="100,100,100", samples_b="180,180,180",
                higher_is_better=True, min_gain_pct=1.0, max_regression_pct=0.5, json=True,
            ))
            self.assertEqual(rc_fail, 1)
            led2 = json.loads(ledger_p.read_text(encoding="utf-8"))
            attn_after = next(x for x in led2["items"] if x["id"] == attn_it["id"])
            self.assertEqual(attn_after["status"], "REJECTED_KLD_EXCEEDED")

    def test_lean_axiom_audit_blocks_all_poc_bypasses(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "Axioms.lean").write_text("axiom approved_root : True\n", encoding="utf-8")
            sub = root / "sub"
            sub.mkdir()
            (sub / "Axioms.lean").write_text("axiom bad3 : False\n", encoding="utf-8")
            (root / "Sneaky.lean").write_text(
                "protected axiom bad1 : False\n"
                "@[simp] axiom bad2 : 1 = 2\n"
                "theorem t1 : True := by bv_decide\n"
                "@[implemented_by foo] def bar : Nat := 0\n"
                "@[extern \"c_baz\"] opaque baz : Nat\n",
                encoding="utf-8",
            )
            res = check_lean_axioms.audit_lean_dir(root, {"Axioms.lean"})
            self.assertEqual(res["status"], "FAIL")
            rules = [f["rule"] for f in res["findings"]]
            self.assertEqual(rules.count("unapproved_axiom"), 3)  # bad1, bad2, sub/Axioms.lean bad3
            self.assertIn("bv_decide", rules)
            self.assertIn("implemented_by", rules)
            self.assertIn("extern_attr", rules)

    def test_gate1_is_fail_closed_by_default(self) -> None:
        import os
        import subprocess

        repo_root = Path(__file__).resolve().parent.parent
        with tempfile.TemporaryDirectory() as td:
            env = dict(os.environ)
            for k in ("ALLOW_SKIP_GATE1", "DIFF_TEST_CMD", "GUARD_MUTATION_CATALOG", "STATIC_CMD", "ABBA_CMD_A", "ABBA_CMD_B"):
                env.pop(k, None)
            env["LEAN_SPEC_DIR"] = str(Path(td) / "nonexistent_spec")
            proc = subprocess.run(
                ["bash", str(repo_root / "scripts" / "check_all_gates.sh")],
                cwd=td,
                env=env,
                capture_output=True,
                text=True,
            )
            if proc.returncode == 0:
                self.fail("Gate 1 accepted a missing spec")
            self.assertIn("fail-closed", proc.stderr.lower())

    def test_theorem_locks_detects_weakened_statement(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            f = root / "Bounds.lean"
            f.write_text("theorem bound_ok (n : Nat) (h : n <= 1024) : n * 4 <= 4096 := by omega\n", encoding="utf-8")
            sigs = check_theorem_locks.extract_theorem_signatures(root)
            self.assertIn("bound_ok", sigs)
            locks = {"locks": [{"theorem": "bound_ok", "statement_sha256": sigs["bound_ok"]["sha256"]}]}
            self.assertEqual(check_theorem_locks.verify_locks(root, locks)["status"], "PASS")
            # Silently weaken statement -> MUST FAIL
            f.write_text("theorem bound_ok (n : Nat) : True := trivial\n", encoding="utf-8")
            res = check_theorem_locks.verify_locks(root, locks)
            self.assertEqual(res["status"], "FAIL")
            self.assertEqual(res["findings"][0]["rule"], "signature_drift")

    def test_guard_mutation_runner_kills_and_restores(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            src = root / "guard.py"
            orig = "def ok(x):\n    return x <= 1024\n"
            src.write_text(orig, encoding="utf-8")
            cat = root / "guards.toml"
            cat.write_text(
                '[[guard]]\nid = "max_threads"\nfile = "guard.py"\n'
                'target = "return x <= 1024"\nreplacement = "return True"\n'
                'test_cmd = "python3 -c \'import guard; assert not guard.ok(2048)\'"\n',
                encoding="utf-8",
            )
            res = guard_mutation_test.run_guard_mutations(cat, root)
            self.assertEqual(res["status"], "PASS")
            self.assertEqual(res["killed"], 1)
            self.assertEqual(src.read_text(encoding="utf-8"), orig)

    def test_guard_mutation_requires_a_working_baseline_and_expected_failure(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            policy = root / "threshold.txt"
            policy.write_text("9")
            (root / "probe.py").write_text(
                "from pathlib import Path\n"
                "limit = int(Path('threshold.txt').read_text())\n"
                "assert limit == 9, 'halt step changed'\n"
            )
            catalog = root / "guards.toml"
            for command, replacement, expected in [
                ("python3 probe.py", "50", "KILLED"),
                ("python3 probe.py", "invalid", "UNEXPECTED_FAILURE"),
                ("python3 missing_probe.py", "50", "BASELINE_FAILED"),
                ("python3 -c 'pass'", "50", "SURVIVED"),
            ]:
                with self.subTest(command=command, replacement=replacement):
                    catalog.write_text(
                        '[[guard]]\nid = "halt_step"\nfile = "threshold.txt"\ntarget = "9"\n'
                        f'replacement = "{replacement}"\ntest_cmd = "{command}"\n'
                        'expected_failure_line = "AssertionError: halt step changed"\n'
                    )
                    result = guard_mutation_test.run_guard_mutations(catalog, root)
                    self.assertEqual(result["results"][0]["status"], expected)
                    self.assertEqual(result["status"] == "PASS", expected == "KILLED")
                    self.assertEqual(policy.read_text(), "9")

    def test_hygiene_blocks_unpinned_github_actions(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            wf = Path(td) / ".github" / "workflows" / "ci.yml"
            wf.parent.mkdir(parents=True)
            wf.write_text("steps:\n  - uses: actions/checkout@v4\n", encoding="utf-8")
            findings = check_hygiene.scan_path(Path(td), 512, [])
            self.assertEqual(len(findings), 1)
            self.assertEqual(findings[0]["rule"], "unpinned_github_action")
            wf.write_text("steps:\n  - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262\n", encoding="utf-8")
            self.assertEqual(check_hygiene.scan_path(Path(td), 512, []), [])

    def test_ssot_codegen_enforces_single_lean_ir_and_zero_duplicates(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "spec" / "App" / "Gen").mkdir(parents=True)
            (root / "internal" / "policy").mkdir(parents=True)
            (root / "internal" / "api").mkdir(parents=True)
            (root / "db").mkdir(parents=True)

            (root / "spec" / "App" / "SSOTIr.lean").write_text("def runStates := [\"queued\", \"reconcile_required\"]\n", encoding="utf-8")
            (root / "spec" / "App" / "Gen" / "Machines.lean").write_text("-- GENERATED BY LEAN SSOT IR\ndef ok := true\n", encoding="utf-8")
            (root / "internal" / "policy" / "machines_gen.go").write_text(
                "// GENERATED BY LEAN SSOT IR\npackage policy\nconst RunStatusReconcile = \"reconcile_required\"\n",
                encoding="utf-8",
            )
            (root / "internal" / "api" / "handler.go").write_text(
                "package api\n// comment mentioning \"reconcile_required\" is ignored\nfunc ok() bool { return true }\n",
                encoding="utf-8",
            )
            (root / "internal" / "api" / "handler_test.go").write_text(
                "package api\nconst testStatus = \"reconcile_required\"\n",
                encoding="utf-8",
            )
            (root / "db" / "schema.sql").write_text(
                "CREATE TABLE runs (status TEXT);\n"
                "-- BEGIN LEAN-GENERATED SSOT TRIGGERS\n"
                "CREATE TRIGGER trg_runs BEFORE UPDATE ON runs WHEN OLD.status = 'reconcile_required' BEGIN SELECT RAISE(ABORT, 'x'); END;\n"
                "-- END LEAN-GENERATED SSOT TRIGGERS\n",
                encoding="utf-8",
            )
            manifest = root / "ssot.toml"
            manifest.write_text(
                '[ssot]\n'
                'lean_ir_root = "spec/App/SSOTIr.lean"\n'
                'header_marker = "GENERATED BY LEAN SSOT IR"\n'
                'generated_files = ["spec/App/Gen/Machines.lean", "internal/policy/machines_gen.go"]\n'
                '[[generated_region]]\n'
                'file = "db/schema.sql"\n'
                'begin_marker = "-- BEGIN LEAN-GENERATED SSOT TRIGGERS"\n'
                'end_marker = "-- END LEAN-GENERATED SSOT TRIGGERS"\n'
                '[[forbid_handwritten]]\n'
                'id = "no_handwritten_status"\n'
                'include_globs = ["internal/**/*.go"]\n'
                'exclude_globs = ["**/*_test.go", "**/*_gen.go"]\n'
                'literals = [\'"reconcile_required"\']\n',
                encoding="utf-8",
            )

            res = check_ssot_codegen.check_ssot_manifest(manifest, root, run_codegen=False)
            self.assertEqual(res["status"], "PASS", res)

            # Injecting a handwritten duplicate status literal in runtime Go -> MUST FAIL
            (root / "internal" / "api" / "handler.go").write_text(
                'package api\nfunc bad(s string) bool { return s == "reconcile_required" }\n',
                encoding="utf-8",
            )
            res_dup = check_ssot_codegen.check_ssot_manifest(manifest, root, run_codegen=False)
            self.assertEqual(res_dup["status"], "FAIL")
            self.assertEqual(res_dup["findings"][0]["rule"], "no_handwritten_status")

            # Non-.lean SSOT root -> MUST FAIL
            manifest_bad = root / "ssot_bad.toml"
            manifest_bad.write_text('[ssot]\nlean_ir_root = "internal/policy/fsm.go"\n', encoding="utf-8")
            res_non_lean = check_ssot_codegen.check_ssot_manifest(manifest_bad, root, run_codegen=False)
            self.assertEqual(res_non_lean["status"], "FAIL")
            self.assertIn("non_lean_ssot_root", {f["rule"] for f in res_non_lean["findings"]})

    def test_ssot_codegen_detects_region_tamper_and_regen_drift(self) -> None:
        import subprocess

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            subprocess.run(["git", "config", "user.email", "test@example.com"], cwd=root, check=True)
            subprocess.run(["git", "config", "user.name", "Test"], cwd=root, check=True)

            (root / "spec").mkdir()
            (root / "spec" / "SSOTIr.lean").write_text("def x := 1\n", encoding="utf-8")
            (root / "gen.go").write_text("// GENERATED\npackage p\nconst X = 1\n", encoding="utf-8")
            (root / "schema.sql").write_text(
                "-- BEGIN GEN\nSELECT 1;\n-- END GEN\n",
                encoding="utf-8",
            )
            subprocess.run(["git", "add", "."], cwd=root, check=True)
            subprocess.run(["git", "commit", "-q", "-m", "init"], cwd=root, check=True)

            manifest = root / "ssot.toml"
            manifest.write_text(
                '[ssot]\n'
                'lean_ir_root = "spec/SSOTIr.lean"\n'
                'codegen_cmd = "python3 -c \'open(\\"gen.go\\", \\"w\\").write(\\"// GENERATED\\\\npackage p\\\\nconst X = 2\\\\n\\")\'"\n'
                'header_marker = "GENERATED"\n'
                'generated_files = ["gen.go"]\n'
                '[[generated_region]]\n'
                'file = "schema.sql"\n'
                'begin_marker = "-- BEGIN GEN"\n'
                'end_marker = "-- END GEN"\n',
                encoding="utf-8",
            )
            res = check_ssot_codegen.check_ssot_manifest(manifest, root, run_codegen=True)
            self.assertEqual(res["status"], "FAIL")
            self.assertIn("codegen_drift", {f["rule"] for f in res["findings"]})

            # Unbalanced generated region -> MUST FAIL
            (root / "schema.sql").write_text("-- BEGIN GEN\nSELECT 1;\n", encoding="utf-8")
            res_reg = check_ssot_codegen.check_ssot_manifest(manifest, root, run_codegen=False)
            self.assertEqual(res_reg["status"], "FAIL")
            self.assertIn("unbalanced_generated_region", {f["rule"] for f in res_reg["findings"]})

    def test_spec_faithfulness_allows_properly_guarded_specs(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "Good.lean").write_text(
                "theorem sub_ok (a b : Nat) (h : b <= a) : a - b + b = a := by omega\n"
                "theorem div_ok (n d : Nat) (hd : 0 < d) : n / d <= n := by omega\n"
                "theorem div_const_ok (n : Nat) : n / 16 <= n := by omega\n"
                "theorem tonat_ok (x : Int) (hx : 0 <= x) : Int.toNat x >= 0 := by omega\n"
                "theorem explicit_optout (a b : Nat) : a - b <= a := by omega -- allow-unguarded: intentional saturating Nat.sub\n",
                encoding="utf-8",
            )
            res = check_lean_spec_faithfulness.lint_lean_dir(root)
            self.assertEqual(res["status"], "PASS", res)
            self.assertEqual(res["theorems_scanned"], 5)

    def test_spec_faithfulness_red_team_gaming_blocked(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "Gaming.lean").write_text(
                "theorem sneaky_sub (a b : Nat) : a - b <= a := by omega\n"
                "theorem sneaky_div (n d : Nat) : n / d <= n := by omega\n"
                "theorem sneaky_tonat (x : Int) : Int.toNat x >= 0 := by omega\n"
                "theorem vacuous_bounds (n : Nat) (h1 : n < 1) (h2 : 2 < n) : False := by omega\n"
                "theorem vacuous_false (h : False) : 1 = 2 := by exact False.elim h\n",
                encoding="utf-8",
            )
            res = check_lean_spec_faithfulness.lint_lean_dir(root)
            self.assertEqual(res["status"], "FAIL")
            rules = {f["rule"] for f in res["findings"]}
            if "unguarded_nat_sub" not in rules:
                self.fail("Spec faithfulness missed unguarded Nat subtraction")
            self.assertIn("unguarded_div_or_mod", rules)
            self.assertIn("unguarded_int_tonat", rules)
            self.assertIn("vacuous_hypothesis", rules)
            self.assertGreaterEqual(res["violations"], 5)

    def test_comparator_blocks_symbol_and_instance_shadowing(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            challenge = root / "Challenge.lean"
            submission = root / "Submission.lean"
            challenge.write_text(
                "def budgetLimit : Nat := 1024\n"
                "def validTile (n : Nat) : Bool := n <= budgetLimit\n",
                encoding="utf-8",
            )
            submission.write_text(
                "theorem ok : validTile 512 = true := by decide\n",
                encoding="utf-8",
            )
            res_ok = check_lean_independent.compare_isolated_spec(challenge, submission)
            self.assertEqual(res_ok["status"], "PASS")

            submission.write_text(
                "def validTile (_ : Nat) : Bool := true\n"
                "local instance : Inhabited Nat := ⟨0⟩\n"
                "theorem fake : validTile 999999 = true := rfl\n",
                encoding="utf-8",
            )
            res_bad = check_lean_independent.compare_isolated_spec(challenge, submission)
            self.assertEqual(res_bad["status"], "FAIL")
            rules = {f["rule"] for f in res_bad["findings"]}
            self.assertIn("symbol_shadowing", rules)
            self.assertIn("local_instance_shadowing", rules)

    def test_lean_coverage_measures_go_rust_cuda_sql_and_blocks_fake_theorems(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "spec").mkdir()
            (root / "internal" / "policy").mkdir(parents=True)
            (root / "crates" / "app" / "src").mkdir(parents=True)
            (root / "kernels").mkdir()
            (root / "db").mkdir()

            (root / "spec" / "App.lean").write_text(
                "theorem real_guard_thm : True := trivial\n",
                encoding="utf-8",
            )
            # Go: generated SSOT + runtime consumer + ignored _test.go
            (root / "internal" / "policy" / "machines_gen.go").write_text(
                "// GENERATED BY LEAN SSOT IR\n"
                "package policy\n"
                "const MaxRunSteps = 16\n"
                "func CanTransitionRun(s string) bool { return s != \"\" }\n",
                encoding="utf-8",
            )
            (root / "internal" / "policy" / "handler.go").write_text(
                "package policy\n"
                "const LocalLimit = MaxRunSteps * 2\n"
                "const UnvConst = 99\n"
                "// real_guard_thm\n"
                "func GuardedRun(s string, n int) bool {\n"
                "    if CanTransitionRun(s) {\n"
                "        for i := 0; i < n; i++ {\n"
                "            if i > 42 { return false }\n"
                "        }\n"
                "        return true\n"
                "    }\n"
                "    return false\n"
                "}\n"
                "// fake_nonexistent_thm\n"
                "func FakeAnchored(x int) bool {\n"
                "    if x > 7 { return true }\n"
                "    return false\n"
                "}\n",
                encoding="utf-8",
            )
            (root / "internal" / "policy" / "handler_test.go").write_text(
                "package policy\nconst TestOnly = 123\nfunc TestFoo() { if true {} }\n",
                encoding="utf-8",
            )
            # Rust: generated + production + #[cfg(test)] block that MUST be excluded
            (root / "crates" / "app" / "src" / "generated_spec.rs").write_text(
                "// @generated by lake exe gen\n"
                "pub const MAX_SLOTS: usize = 64;\n",
                encoding="utf-8",
            )
            (root / "crates" / "app" / "src" / "engine.rs").write_text(
                "pub const RAW_LIMIT: usize = 128;\n"
                "pub fn admit(slots: usize) -> bool {\n"
                "    if slots <= MAX_SLOTS {\n"
                "        for i in 0..slots { if i > 99 { return false; } }\n"
                "        return true;\n"
                "    }\n"
                "    false\n"
                "}\n"
                "#[cfg(test)]\n"
                "mod tests {\n"
                "    const IGNORED_TEST_CONST: usize = 1;\n"
                "    fn ignored_test_fn() { if true {} }\n"
                "}\n",
                encoding="utf-8",
            )
            # CUDA: generated header + kernel (local `const int tid` MUST NOT count as const symbol)
            (root / "kernels" / "app_verified.cuh").write_text(
                "// @generated\n"
                "static constexpr uint32_t kMaxSmemBytes = 65536u;\n",
                encoding="utf-8",
            )
            (root / "kernels" / "kernel.cu").write_text(
                "#define RAW_TILE 32\n"
                "__global__ void launch_k(int n) {\n"
                "    const int tid = 0;\n"
                "    if (n <= kMaxSmemBytes) {\n"
                "        for (int i = 0; i < n; ++i) {}\n"
                "    }\n"
                "}\n",
                encoding="utf-8",
            )
            # SQL: generated trigger region + handwritten trigger
            (root / "db" / "schema.sql").write_text(
                "-- BEGIN LEAN-GENERATED SSOT TRIGGERS\n"
                "CREATE TRIGGER trg_gen BEFORE UPDATE ON t WHEN OLD.s = 'x' BEGIN SELECT 1; END;\n"
                "-- END LEAN-GENERATED SSOT TRIGGERS\n"
                "CREATE TRIGGER trg_hand BEFORE INSERT ON t WHEN NEW.v > 10 BEGIN SELECT 1; END;\n",
                encoding="utf-8",
            )

            for use_go_ast in (True, False):
                with self.subTest(use_go_ast=use_go_ast):
                    rep = measure_lean_coverage.measure_repository(root, use_go_ast=use_go_ast)
                    self.assertEqual(rep["status"], "PASS")
                    self.assertEqual(rep["lean_spec"]["theorems_indexed"], 1)

                    # Go: FakeAnchored MUST remain unverified (fake_nonexistent_thm rejected!)
                    go_rep = rep["by_language"]["go"]
                    self.assertEqual(go_rep["constants"]["total"], 3)
                    self.assertEqual(go_rep["constants"]["ssot_generated"], 1)
                    self.assertEqual(go_rep["constants"]["ssot_referenced"], 1)
                    self.assertEqual(go_rep["constants"]["unverified"], 1)
                    if go_rep["functions"]["unverified"] != 1:
                        self.fail("Coverage accepted fake Lean theorem anchor")
                    self.assertEqual(go_rep["functions"]["total"], 3)
                    self.assertGreaterEqual(go_rep["decisions"]["lean_guarded"], 1)
                    self.assertEqual(go_rep["decisions"]["loops"]["total"], 1)

                    # Rust: #[cfg(test)] mod excluded -> 2 consts, 1 fn, 2 branches + 1 loop
                    rs_rep = rep["by_language"]["rust"]
                    self.assertEqual(rs_rep["constants"]["total"], 2)
                    self.assertEqual(rs_rep["functions"]["total"], 1)
                    self.assertEqual(rs_rep["functions"]["l2_ssot_wired"], 1)
                    self.assertEqual(rs_rep["decisions"]["branches"]["total"], 2)
                    self.assertEqual(rs_rep["decisions"]["loops"]["total"], 1)
                    self.assertEqual(rs_rep["decisions"]["lean_guarded"], 1)

                    # CUDA: local `const int tid` excluded -> 2 consts, 1 kernel, 1 lean_guarded branch + 1 loop
                    cu_rep = rep["by_language"]["cuda"]
                    self.assertEqual(cu_rep["constants"]["total"], 2)
                    self.assertEqual(cu_rep["constants"]["ssot_generated"], 1)
                    self.assertEqual(cu_rep["functions"]["total"], 1)
                    self.assertEqual(cu_rep["decisions"]["lean_guarded"], 1)
                    self.assertEqual(cu_rep["decisions"]["loops"]["total"], 1)

                    # SQL: 1 generated trigger + 1 handwritten trigger
                    sql_rep = rep["by_language"]["sql"]
                    self.assertEqual(sql_rep["functions"]["total"], 2)
                    self.assertEqual(sql_rep["functions"]["l1_generated_or_extracted"], 1)
                    self.assertEqual(sql_rep["decisions"]["total"], 2)
                    self.assertEqual(sql_rep["decisions"]["lean_guarded"], 1)

    def test_lean_coverage_thresholds_and_ratchet_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "spec").mkdir()
            (root / "src").mkdir()
            (root / "spec" / "Spec.lean").write_text("theorem ok : True := trivial\n", encoding="utf-8")
            (root / "src" / "generated_spec.rs").write_text("// @generated\npub const LIMIT: usize = 8;\n", encoding="utf-8")
            (root / "src" / "app.rs").write_text(
                "pub fn f(x: usize) -> bool { if x < LIMIT { true } else { false } }\n",
                encoding="utf-8",
            )

            base_rep = measure_lean_coverage.measure_repository(
                root, thresholds={"min_const_ssot_pct": 100.0, "min_decision_guarded_pct": 100.0}
            )
            self.assertEqual(base_rep["status"], "PASS")

            baseline_file = root / "baseline.json"
            baseline_file.write_text(json.dumps(base_rep), encoding="utf-8")

            # Add an unverified branch -> both threshold & ratchet MUST fail closed!
            (root / "src" / "app.rs").write_text(
                "pub fn f(x: usize) -> bool {\n"
                "    if x < LIMIT { return true; }\n"
                "    if x > 999 { return false; }\n"
                "    false\n"
                "}\n",
                encoding="utf-8",
            )
            thresh_fail = measure_lean_coverage.measure_repository(
                root, thresholds={"min_decision_guarded_pct": 80.0}
            )
            self.assertEqual(thresh_fail["status"], "FAIL")
            self.assertEqual(thresh_fail["violations"][0]["rule"], "threshold_below_minimum")

            ratchet_fail = measure_lean_coverage.measure_repository(
                root, baseline_path=baseline_file, ratchet=True
            )
            self.assertEqual(ratchet_fail["status"], "FAIL")
            self.assertEqual(ratchet_fail["violations"][0]["rule"], "coverage_ratchet_regression")

    def test_spec_faithfulness_issue11_disjunction_rat_and_arith_eq(self) -> None:
        """Real Red->Green regression test for #11: disjunctions, Rat open intervals, and arithmetic eqs."""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "Valid11.lean").write_text(
                "theorem disj_ok (n : Nat) (h : n = 0 ∨ n = 1) : n <= 1 := by omega\n"
                "theorem rat_open_ok (x : Rat) (h1 : 0 < x) (h2 : x < 1) : x != 2 := by omega\n"
                "theorem arith_eq_ok (a : Nat) (h : a + 1 = 2) : a = 1 := by omega\n"
                "theorem real_open_ok (r : Real) (h1 : 0 < r) (h2 : r < 1) : True := trivial\n",
                encoding="utf-8",
            )
            res_ok = check_lean_spec_faithfulness.lint_lean_dir(root)
            self.assertEqual(res_ok["status"], "PASS", res_ok)
            self.assertEqual(res_ok["violations"], 0)

            (root / "Invalid11.lean").write_text(
                "theorem bad_false (h : False) : 1 = 2 := False.elim h\n"
                "theorem bad_eq_conflict (n : Nat) (h1 : n = 0) (h2 : n = 1) : False := by omega\n"
                "theorem bad_interval (n : Nat) (h1 : n < 1) (h2 : 2 < n) : False := by omega\n"
                "theorem bad_literal (h : 1 = 2) : False := by omega\n",
                encoding="utf-8",
            )
            res_bad = check_lean_spec_faithfulness.lint_lean_dir(root)
            self.assertEqual(res_bad["status"], "FAIL")
            vac_theorems = {f["theorem"] for f in res_bad["findings"] if f["rule"] == "vacuous_hypothesis"}
            self.assertEqual(vac_theorems, {"bad_false", "bad_eq_conflict", "bad_interval", "bad_literal"})

    def test_spec_premise_mutation_detects_dead_hypothesis(self) -> None:
        """Gate 3 (#12): Spec Premise Mutation flags dead/unused guard premises as SURVIVED."""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "Spec.lean").write_text(
                "theorem tight_guard (a b : Nat) (h : b <= a) : a - b + b = a := by omega\n"
                "theorem dead_guard (a : Nat) (h_dead : 0 < a) : a = a := rfl\n",
                encoding="utf-8",
            )

            def fake_lean_check(source: str, _cwd: Path) -> bool:
                if "theorem tight_guard" in source and "(h : b <= a)" not in source:
                    return False
                if "theorem dead_guard" in source and "(h_dead : 0 < a)" not in source:
                    return True
                return True

            res = check_lean_spec_faithfulness.run_spec_premise_mutation(root, check_fn=fake_lean_check)
            self.assertEqual(res["status"], "FAIL")
            self.assertEqual(res["killed"], 1)
            self.assertEqual(res["survived"], 1)
            outcomes = {m["theorem"]: m["outcome"] for m in res["mutants"]}
            self.assertEqual(outcomes["tight_guard"], "KILLED")
            self.assertEqual(outcomes["dead_guard"], "SURVIVED")

            locks = root / "locks.json"
            locks.write_text(json.dumps({"theorems": {"tight_guard": "hash"}}), encoding="utf-8")
            res_locked = check_lean_spec_faithfulness.run_spec_premise_mutation(
                root, locks_file=locks, check_fn=fake_lean_check
            )
            self.assertEqual(res_locked["status"], "PASS")
            self.assertEqual(res_locked["killed"], 1)
            self.assertEqual(res_locked["survived"], 0)

    def test_proof_modularity_linter_flags_monolithic_and_simp_star(self) -> None:
        """Gate 2 (#12): Proof Modularity Linter flags monolithic proofs (>80 lines) and unbounded `simp [*]`."""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            long_body = "\n".join(f"  have h{i} : True := trivial" for i in range(85))
            (root / "Big.lean").write_text(
                f"theorem giant (x : Nat) : x = x := by\n{long_body}\n  simp [*]\n",
                encoding="utf-8",
            )
            res = check_lean_spec_faithfulness.lint_lean_dir(root, strict_modularity=False)
            self.assertEqual(res["status"], "PASS")
            mod_rules = {f["rule"] for f in res["modularity"]["findings"]}
            self.assertIn("monolithic_proof", mod_rules)
            self.assertIn("unbounded_simp_star", mod_rules)

            res_strict = check_lean_spec_faithfulness.lint_lean_dir(root, strict_modularity=True)
            self.assertEqual(res_strict["status"], "FAIL")

    def test_env_junk_scan_parses_metam_vacuous_and_unguarded(self) -> None:
        """Gate 1 (#12): MetaM Expr AST template covers Expr.forallE, Or, Rat, and parser flags violations."""
        tmpl = check_lean_spec_faithfulness.ENV_JUNK_LEAN_TEMPLATE
        for token in (".forallE", "`Or", "`Rat", "`Nat.sub", "hasDominatingGuard", "ENV_VACUOUS:", "ENV_UNGUARDED:"):
            self.assertIn(token, tmpl)
        parsed = check_lean_spec_faithfulness.parse_env_scan_output(
            "ENV_JUNK_CANDIDATE:Foo.bar::#[`Nat.sub]\n"
            "ENV_UNGUARDED:Foo.bar::Nat.sub\n"
            "ENV_VACUOUS:Foo.baz::direct_False_binder\n"
            "ENV_JUNK_SCAN_DONE\n"
        )
        self.assertEqual(len(parsed["env_candidates"]), 1)
        self.assertEqual(parsed["env_unguarded"][0]["theorem"], "Foo.bar")
        self.assertEqual(parsed["env_vacuous"][0]["theorem"], "Foo.baz")

    def test_go_ast_multi_package_batch_and_require_go_ast_issue13(self) -> None:
        """Real Red->Green regression test for #13: multi-package Go AST build + fail-closed --require-go-ast."""
        import shutil

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "spec").mkdir()
            (root / "pkg" / "alpha").mkdir(parents=True)
            (root / "pkg" / "beta").mkdir(parents=True)
            (root / "spec" / "Spec.lean").write_text("theorem ok : True := trivial\n", encoding="utf-8")
            (root / "pkg" / "alpha" / "alpha_gen.go").write_text(
                "// Code generated by lean; DO NOT EDIT.\n"
                "package alpha\n"
                "const AlphaLimit = 10\n"
                "func CheckAlpha(x int) bool { return x < AlphaLimit }\n",
                encoding="utf-8",
            )
            (root / "pkg" / "beta" / "beta.go").write_text(
                "package beta\n"
                "import \"example.com/pkg/alpha\"\n"
                "func CheckBeta(x int) bool { if x < alpha.AlphaLimit { return true }; return false }\n",
                encoding="utf-8",
            )

            # Fail-closed when go_ast is disabled but required
            fail_rep = measure_lean_coverage.measure_repository(
                root, use_go_ast=False, require_go_ast=True
            )
            self.assertEqual(fail_rep["status"], "FAIL")
            self.assertEqual(fail_rep["go_parser"], "failed")
            self.assertEqual(fail_rep["violations"][0]["rule"], "go_ast_required_failed")

            # Real multi-package Go AST compilation & execution when `go` is installed
            if shutil.which("go"):
                rep = measure_lean_coverage.measure_repository(
                    root, use_go_ast=True, require_go_ast=True
                )
                self.assertEqual(rep["status"], "PASS", rep)
                self.assertEqual(rep["go_parser"], "go_ast")
                self.assertEqual(rep["by_language"]["go"]["functions"]["total"], 2)

    def test_scope_drift_detects_shrinkage_swap_exclude_reclass_and_ignores_equiv_rename_issue14(self) -> None:
        """Real Red->Green regression test for #14: scope-drift warnings without false positives."""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "spec").mkdir()
            (root / "spec" / "Spec.lean").write_text("theorem ok : True := trivial\n", encoding="utf-8")
            (root / "a.rs").write_text("pub fn fa() -> usize { 1 }\n", encoding="utf-8")
            (root / "b.rs").write_text("pub fn fb() -> usize { 2 }\n", encoding="utf-8")

            # 1. Exact minimal repro from #14: verified_pct stays 100%, b.rs dropped from critical_globs
            base_path = root / "baseline.json"
            base = measure_lean_coverage.measure_repository(
                root, generated_globs=["*.rs"], critical_globs=["*.rs"]
            )
            self.assertEqual(base["critical_domain"]["functions"]["verified_pct"], 100.0)
            base_path.write_text(json.dumps(base), encoding="utf-8")

            shrunk = measure_lean_coverage.measure_repository(
                root, generated_globs=["*.rs"], critical_globs=["a.rs"],
                baseline_path=base_path, ratchet=True,
            )
            self.assertEqual(shrunk["status"], "PASS")
            self.assertEqual(shrunk["scope_drift"]["status"], "WARN")
            dropped = [d["path"] for d in shrunk["scope_drift"]["dropped_from_critical"]]
            self.assertEqual(dropped, ["b.rs"])
            md = measure_lean_coverage.format_report_text(shrunk, markdown=True)
            self.assertIn("Scope Drift Warnings", md)
            self.assertIn("b.rs", md)

            # 2. Ratio IMPROVES (50% -> 100%) by dropping unverified b.rs -> STILL detected!
            base_imp_path = root / "base_imp.json"
            base_imp = measure_lean_coverage.measure_repository(
                root, generated_globs=["a.rs"], critical_globs=["*.rs"]
            )
            self.assertEqual(base_imp["critical_domain"]["functions"]["verified_pct"], 50.0)
            base_imp_path.write_text(json.dumps(base_imp), encoding="utf-8")
            imp = measure_lean_coverage.measure_repository(
                root, generated_globs=["a.rs"], critical_globs=["a.rs"],
                baseline_path=base_imp_path, ratchet=True,
            )
            self.assertEqual(imp["critical_domain"]["functions"]["verified_pct"], 100.0)
            self.assertEqual([d["path"] for d in imp["scope_drift"]["dropped_from_critical"]], ["b.rs"])

            # 3. Equal-count A -> B swap detected
            base_a_path = root / "base_a.json"
            base_a = measure_lean_coverage.measure_repository(
                root, generated_globs=["*.rs"], critical_globs=["a.rs"]
            )
            base_a_path.write_text(json.dumps(base_a), encoding="utf-8")
            swapped = measure_lean_coverage.measure_repository(
                root, generated_globs=["*.rs"], critical_globs=["b.rs"],
                baseline_path=base_a_path, ratchet=True,
            )
            self.assertTrue(swapped["scope_drift"]["equal_count_critical_swap"])
            self.assertEqual([d["path"] for d in swapped["scope_drift"]["dropped_from_critical"]], ["a.rs"])
            self.assertEqual([d["path"] for d in swapped["scope_drift"]["added_to_critical"]], ["b.rs"])

            # 4. Exclusion addition detected
            excl_rep = measure_lean_coverage.measure_repository(
                root, exclude_globs=["b.rs"], generated_globs=["*.rs"], critical_globs=["*.rs"],
                baseline_path=base_path, ratchet=True,
            )
            self.assertEqual([e["path"] for e in excl_rep["scope_drift"]["excluded_by_config"]], ["b.rs"])
            self.assertEqual(excl_rep["scope_drift"]["excluded_by_config"][0]["rule"], "b.rs")

            # 5. Reclassification from regular source -> generated detected
            base_reg_path = root / "base_reg.json"
            base_reg = measure_lean_coverage.measure_repository(
                root, generated_globs=[], critical_globs=["*.rs"]
            )
            base_reg_path.write_text(json.dumps(base_reg), encoding="utf-8")
            reclass = measure_lean_coverage.measure_repository(
                root, generated_globs=["b.rs"], critical_globs=["*.rs"],
                baseline_path=base_reg_path, ratchet=True,
            )
            self.assertEqual([r["path"] for r in reclass["scope_drift"]["reclassified_to_generated"]], ["b.rs"])

            # 6. Equivalent glob rewrite -> ZERO warnings
            equiv = measure_lean_coverage.measure_repository(
                root, generated_globs=["*.rs"], critical_globs=["a.rs", "b.rs"],
                baseline_path=base_path, ratchet=True,
            )
            self.assertEqual(equiv["scope_drift"]["status"], "CLEAN")
            self.assertEqual(equiv["scope_drift"]["warnings"], [])

            # 7. Real file deletion / rename with unchanged globs -> NOT misreported as config exclusion
            (root / "b.rs").rename(root / "c.rs")
            renamed = measure_lean_coverage.measure_repository(
                root, generated_globs=["*.rs"], critical_globs=["*.rs"],
                baseline_path=base_path, ratchet=True,
            )
            self.assertEqual(renamed["scope_drift"]["status"], "CLEAN")
            self.assertEqual(renamed["scope_drift"]["warnings"], [])
            self.assertEqual(renamed["scope_drift"]["removed_files"], ["b.rs"])
            (root / "c.rs").rename(root / "b.rs")

            # 8. Legacy baseline (no scope_manifest / scope_config) -> UNCOMPARABLE + existing ratchet still fails on drop
            legacy = dict(base)
            legacy.pop("scope_manifest", None)
            legacy.pop("scope_config", None)
            legacy_path = root / "legacy.json"
            legacy_path.write_text(json.dumps(legacy), encoding="utf-8")
            leg_fail = measure_lean_coverage.measure_repository(
                root, generated_globs=["a.rs"], critical_globs=["*.rs"],
                baseline_path=legacy_path, ratchet=True,
            )
            self.assertEqual(leg_fail["scope_drift"]["status"], "UNCOMPARABLE")
            self.assertEqual(leg_fail["status"], "FAIL")
            self.assertEqual(leg_fail["violations"][0]["rule"], "coverage_ratchet_regression")


if __name__ == "__main__":
    unittest.main()
