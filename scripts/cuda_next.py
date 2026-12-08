#!/usr/bin/env python3
"""Deterministic CUDA Next-Action Prescriber & Stateful Hill-Climbing CLI.

Turns open-ended CUDA performance investigation into a mechanical state machine:
  1. `scan`   : Joins Nsight Systems (.sqlite) + SASS/resource dumps (`cuobjdump`)
                + target GPU hardware specs to detect, quantify (in est. saved us),
                and rank bottlenecks into a persistent JSON ledger (`opt_ledger.json`).
  2. `next`   : Emits ONLY the #1 highest-value untried action with exact kernel
                names, byte/tile deltas, and verification commands — or signals
                `STOP_PLATEAU_REACHED` after N consecutive noise rejections.
  3. `verify` : Runs parity check + interleaved ABBA benchmark (via commands or
                pre-collected sample lists), records `KEPT` or `REJECTED_*` in
                the ledger so failed ideas are never retried after compaction.
  4. `status` : Prints a PR-ready Markdown receipt of kept wins, rejected trials,
                and remaining backlog.
"""
from __future__ import annotations

import argparse
import csv
import json
import math
import re
import sqlite3
import statistics
import struct
import subprocess
import sys
import time
from collections import Counter, defaultdict
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

RESERVED_SMEM_PER_CTA = 1024

ARCH_SPECS: dict[str, dict[str, Any]] = {
    "sm_89": {"regs_per_sm": 65536, "max_warps_sm": 48, "max_ctas_sm": 24, "l1_smem_kb": 128, "max_smem_sm_kb": 100, "max_smem_cta_kb": 99, "carveouts_kb": [0, 8, 16, 32, 64, 100]},
    "sm_90a": {"regs_per_sm": 65536, "max_warps_sm": 64, "max_ctas_sm": 32, "l1_smem_kb": 256, "max_smem_sm_kb": 228, "max_smem_cta_kb": 227, "carveouts_kb": [0, 8, 16, 32, 64, 100, 132, 164, 196, 228]},
    "sm_100a": {"regs_per_sm": 65536, "max_warps_sm": 64, "max_ctas_sm": 32, "l1_smem_kb": 256, "max_smem_sm_kb": 228, "max_smem_cta_kb": 227, "carveouts_kb": [0, 8, 16, 32, 64, 100, 132, 164, 196, 228]},
    "sm_120": {"regs_per_sm": 65536, "max_warps_sm": 48, "max_ctas_sm": 32, "l1_smem_kb": 128, "max_smem_sm_kb": 100, "max_smem_cta_kb": 99, "carveouts_kb": [0, 8, 16, 32, 64, 100]},
}

GPU_PRESETS: dict[str, dict[str, Any]] = {
    "rtx_5060_ti": {"arch": "sm_120", "sms": 36, "vram_gb": 16, "l2_mib": 32, "dram_gbs": 448.0, "geforce_half_plain_mma": True, "tflops": {"fp16": 45.0, "bf16": 45.0, "int8": 115.0, "fp8": 150.0, "nvfp4": 250.0}},
    "rtx_5070_ti": {"arch": "sm_120", "sms": 70, "vram_gb": 16, "l2_mib": 48, "dram_gbs": 896.0, "geforce_half_plain_mma": True, "tflops": {"fp16": 95.0, "bf16": 95.0, "int8": 220.0, "fp8": 300.0, "nvfp4": 500.0}},
    "rtx_5080": {"arch": "sm_120", "sms": 84, "vram_gb": 16, "l2_mib": 64, "dram_gbs": 960.0, "geforce_half_plain_mma": True, "tflops": {"fp16": 112.0, "bf16": 112.0, "int8": 260.0, "fp8": 360.0, "nvfp4": 600.0}},
    "rtx_5090": {"arch": "sm_120", "sms": 170, "vram_gb": 32, "l2_mib": 96, "dram_gbs": 1792.0, "geforce_half_plain_mma": True, "tflops": {"fp16": 190.0, "bf16": 190.0, "int8": 480.0, "fp8": 650.0, "nvfp4": 1100.0}},
    "rtx_pro_4000": {"arch": "sm_120", "sms": 70, "vram_gb": 24, "l2_mib": 48, "dram_gbs": 672.0, "geforce_half_plain_mma": False, "tflops": {"fp16": 150.0, "bf16": 150.0, "int8": 190.0, "fp8": 235.0, "nvfp4": 380.0}},
    "rtx_pro_4500": {"arch": "sm_120", "sms": 82, "vram_gb": 32, "l2_mib": 64, "dram_gbs": 896.0, "geforce_half_plain_mma": False, "tflops": {"fp16": 190.0, "bf16": 190.0, "int8": 205.0, "fp8": 255.0, "nvfp4": 420.0}},
    "rtx_pro_5000": {"arch": "sm_120", "sms": 110, "vram_gb": 72, "l2_mib": 96, "dram_gbs": 1344.0, "geforce_half_plain_mma": False, "tflops": {"fp16": 225.0, "bf16": 225.0, "int8": 250.0, "fp8": 310.0, "nvfp4": 510.0}},
    "rtx_pro_6000": {"arch": "sm_120", "sms": 188, "vram_gb": 96, "l2_mib": 128, "dram_gbs": 1792.0, "geforce_half_plain_mma": False, "tflops": {"fp16": 400.0, "bf16": 400.0, "int8": 440.0, "fp8": 550.0, "nvfp4": 900.0}},
}

GPU_ALIASES: dict[str, str] = {
    "rtx_5060_ti_180w": "rtx_5060_ti",
    "rtx_5070_ti_300w": "rtx_5070_ti",
    "5070ti": "rtx_5070_ti",
    "rtx_5090_575w": "rtx_5090",
    "pro4500": "rtx_pro_4500",
    "rtx_pro_4500_200w": "rtx_pro_4500",
    "pro5000": "rtx_pro_5000",
    "rtx_pro_5000_300w": "rtx_pro_5000",
    "pro6000": "rtx_pro_6000",
    "rtx_pro_6000_600w": "rtx_pro_6000",
}

TIER_ORDER = {"P0_BLOCKER": 0, "P1_HIGH": 1, "P2_MEDIUM": 2}
DEFAULT_SATURATION_PCT = 85.0

# Effective bits per element (including typical block-scale overhead) for bandwidth-bound ceiling shifts
EFFECTIVE_BITS: dict[str, float] = {
    "fp32": 32.0,
    "bf16": 16.0,
    "fp16": 16.0,
    "int8": 8.5,   # int8 + block/channel scale
    "fp8": 8.5,    # e4m3 + block/tensor scale
    "nvfp4": 4.5,  # packed e2m1 (4b) + fp8 scale per 16 elems (0.5b)
    "flist3": 3.2,
}

PRECISION_RANK: dict[str, int] = {
    "fp32": 5,
    "bf16": 4,
    "fp16": 4,
    "fp8": 3,
    "int8": 3,
    "nvfp4": 2,
    "flist3": 1,
}


def inspect_source_precision(weights_dir: Path | None, explicit_spec: str | None) -> dict[str, Any]:
    """Determine ground-truth master data precision per module role (`moe`, `ple`, `attn`, `gdn`, `hc`, `default`).

    Reads `config.json`, `hf_quant_config.json`, and `.safetensors` JSON headers (first KB only, zero weight reads)
    when `--weights-dir` is supplied, overlaid with `--source-precision` (e.g. `nvfp4` or `moe=nvfp4,ple=fp8,default=bf16`).
    """
    profile: dict[str, Any] = {
        "roles": {"default": "bf16"},
        "protected_modules": [],
        "detected_from": [],
    }

    if weights_dir and weights_dir.is_dir():
        for cfg_name in ("config.json", "hf_quant_config.json", "quantize_config.json"):
            cp = weights_dir / cfg_name
            if not cp.is_file():
                continue
            try:
                cfg = json.loads(cp.read_text(encoding="utf-8", errors="replace"))
            except Exception:
                continue
            profile["detected_from"].append(cfg_name)
            qcfg = cfg.get("quantization_config") or cfg.get("quantization") or cfg
            qalgo = str(qcfg.get("quant_algo") or qcfg.get("quant_method") or qcfg.get("format") or "").lower()
            if "nvfp4" in qalgo or "fp4" in qalgo:
                profile["roles"]["moe"] = "nvfp4"
                profile["roles"].setdefault("default", "bf16")
            elif "fp8" in qalgo:
                profile["roles"]["moe"] = "fp8"
                profile["roles"]["default"] = "fp8"
            elif "int8" in qalgo:
                profile["roles"]["default"] = "int8"

            not_conv = (
                qcfg.get("modules_to_not_convert")
                or qcfg.get("ignore")
                or qcfg.get("exclude_modules")
                or []
            )
            if isinstance(not_conv, list):
                for item in not_conv:
                    s = str(item).lower()
                    profile["protected_modules"].append(s)
                    if any(k in s for k in ("attn", "qsa")):
                        profile["roles"]["attn"] = "bf16"
                    if any(k in s for k in ("linear_attn", "gdn", "ssm")):
                        profile["roles"]["gdn"] = "bf16"
                    if "hyper_connection" in s or ".hc" in s:
                        profile["roles"]["hc"] = "bf16"
                    if "shared_expert" in s:
                        profile["roles"]["shared_expert"] = "bf16"
                    if "lm_head" in s:
                        profile["roles"]["lm_head"] = "bf16"

        # Fast safetensors header probe (reads ONLY 8-byte header length + JSON metadata, < 1 ms)
        for sf in sorted(weights_dir.glob("*.safetensors"))[:4]:
            try:
                with sf.open("rb") as f:
                    hdr_len_bytes = f.read(8)
                    if len(hdr_len_bytes) < 8:
                        continue
                    hdr_len = struct.unpack("<Q", hdr_len_bytes)[0]
                    if hdr_len <= 0 or hdr_len > 32 * 1024 * 1024:
                        continue
                    hdr = json.loads(f.read(hdr_len).decode("utf-8", errors="replace"))
            except Exception:
                continue
            profile["detected_from"].append(sf.name)
            for tname, meta in hdr.items():
                if tname == "__metadata__" or not isinstance(meta, dict):
                    continue
                tl = tname.lower()
                dt = str(meta.get("dtype") or "").upper()
                shape = meta.get("shape") or []
                if "weight_scale_2" in tl or ("experts" in tl and dt == "U8" and "scale" not in tl):
                    profile["roles"]["moe"] = "nvfp4"
                elif ("ngram" in tl or "ple" in tl) and dt in {"F8_E4M3", "U8", "I8"}:
                    profile["roles"]["ple"] = "fp8"
                elif ("experts" in tl) and dt == "F8_E4M3" and profile["roles"].get("moe") != "nvfp4":
                    profile["roles"]["moe"] = "fp8"
                elif any(k in tl for k in ("self_attn", "qsa")) and dt in {"BF16", "F16"} and shape:
                    profile["roles"].setdefault("attn", "bf16" if dt == "BF16" else "fp16")

    if explicit_spec:
        profile["detected_from"].append("--source-precision")
        for tok in explicit_spec.split(","):
            tok = tok.strip().lower()
            if not tok:
                continue
            if "=" in tok:
                rk, rv = tok.split("=", 1)
                profile["roles"][rk.strip()] = rv.strip()
            else:
                profile["roles"]["default"] = tok

    profile["protected_modules"] = sorted(set(profile["protected_modules"]))
    return profile


def resolve_kernel_source_precision(kname: str, src_profile: dict[str, Any]) -> tuple[str, bool]:
    """Return `(source_dtype, is_protected_unquantized)` for a kernel based on its subsystem role."""
    kl = kname.lower()
    roles = src_profile.get("roles", {})
    prot = src_profile.get("protected_modules", [])

    role = "default"
    if any(k in kl for k in ("moe", "expert", "routed")):
        role = "moe"
    elif any(k in kl for k in ("ple", "engram", "ngram")):
        role = "ple"
    elif "shared" in kl:
        role = "shared_expert"
    elif any(k in kl for k in ("qsa", "attn", "flash", "mha", "gqa")):
        role = "attn"
    elif any(k in kl for k in ("gdn", "ssm", "delta")):
        role = "gdn"
    elif "hc_" in kl or "_hc" in kl or "hyper" in kl:
        role = "hc"
    elif "lm_head" in kl or "logits" in kl:
        role = "lm_head"

    src_dt = roles.get(role, roles.get("default", "bf16"))
    is_prot = any(
        (role == "attn" and any(x in p for x in ("attn", "qsa")))
        or (role == "gdn" and any(x in p for x in ("linear_attn", "gdn", "ssm")))
        or (role == "hc" and ("hyper_connection" in p or "hc" in p))
        or (role == "shared_expert" and "shared_expert" in p)
        or (role == "lm_head" and "lm_head" in p)
        for p in prot
    )
    return src_dt, is_prot


def derive_precision_gate(
    source_dt: str,
    exec_dt: str,
    target_dt: str,
    is_protected: bool = False,
) -> dict[str, Any]:
    """Derive the mandatory verification gate anchored strictly to the ORIGINAL master data precision (`source_dt`)."""
    s = source_dt.lower()
    e = exec_dt.lower()
    t = target_dt.lower()
    s_rank = PRECISION_RANK.get(s, 4)
    t_rank = PRECISION_RANK.get(t, 2)

    # Case 1: Target matches original source data precision (eliminating wasteful runtime upcast, e.g. NVFP4 weights run as FP8/BF16 -> native NVFP4)
    if s == t:
        return {
            "track": "LOSSLESS_0ULP",
            "gate_type": "EXACT_0ULP_VS_SOURCE",
            "reference_precision": s,
            "max_kld_delta": 0.0,
            "double_quant_warning": False,
            "protected_warning": False,
            "gate_summary": f"Source data is already `{s.upper()}`: eliminating `{e.upper()}` intermediate expansion is lossless -> require `0-ULP` exact parity against `{s.upper()}` reference (`max_kld_delta = 0.0`).",
        }

    # Case 2: Source is lower-bit than target (e.g. `NVFP4 -> FP8` or `NVFP4 -> BF16` on-the-fly TC path)
    # E2M1 significands are an exact subset of E4M3/BF16; reference MUST remain the `NVFP4` source (do NOT allow sloppy KLD drift!).
    if s_rank < t_rank:
        exact_mantissa = (s == "nvfp4" and t in {"fp8", "bf16", "fp16", "fp32"}) or (s in {"fp8", "int8"} and t in {"bf16", "fp16", "fp32"})
        max_kld = 0.0 if t in {"bf16", "fp16", "fp32"} else 0.0005
        gate_t = "EXACT_0ULP_VS_SOURCE" if max_kld == 0.0 else "BOUNDED_SCALE_COMPOSE_KLD_VS_SOURCE"
        return {
            "track": "LOSSLESS_0ULP" if max_kld == 0.0 else "STRUCTURAL_PRECISION_SHIFT",
            "gate_type": gate_t,
            "reference_precision": s,
            "max_kld_delta": max_kld,
            "double_quant_warning": False,
            "protected_warning": False,
            "gate_summary": (
                f"Upcast `{s.upper()} -> {t.upper()}` (origin is `{s.upper()}`"
                + (", E2M1 mantissa exact in E4M3/BF16" if exact_mantissa else "")
                + f"): anchor gate strictly to `{s.upper()}` source (`0-ULP` if scales stay split; `ΔKLD <= {max_kld}` if block scales are re-quantized)."
            ),
        }

    # Case 3: Downcasting below original master precision (`s_rank > t_rank`)
    double_quant = s in {"fp8", "int8"} and t in {"nvfp4", "flist3"}
    if s in {"bf16", "fp16", "fp32"} and t in {"fp8", "int8"}:
        max_kld = 0.0015
    elif double_quant:
        max_kld = 0.0035
    else:
        max_kld = 0.0050

    if is_protected:
        # Sensitive layer listed in `modules_to_not_convert` -> tighten KLD gate 2.5x!
        max_kld = round(max_kld / 2.5, 4)

    notes = [f"anchor `eval-kld` to original `{s.upper()}` master (`ΔKLD <= {max_kld}`)"]
    if double_quant:
        notes.append(f"DOUBLE_QUANT_WARNING (`{s.upper()} -> {t.upper()}` compounds rounding; prefer quantizing from `{ 'BF16' }` master if available)")
    if is_protected:
        notes.append("PROTECTED_SENSITIVE_MODULE (`modules_to_not_convert`: require layer-selective KLD & long-context Needle pass)")

    return {
        "track": "STRUCTURAL_PRECISION_SHIFT",
        "gate_type": "KLD_BOUNDED_VS_SOURCE",
        "reference_precision": s,
        "max_kld_delta": max_kld,
        "double_quant_warning": double_quant,
        "protected_warning": is_protected,
        "gate_summary": "; ".join(notes),
    }

NCU_DRAM_KEYS = {
    "dram__throughput.avg.pct_of_peak_sustained_elapsed",
    "gpu__dram_throughput.avg.pct_of_peak_sustained_elapsed",
}
NCU_COMPUTE_KEYS = {
    "sm__pipe_tensor_cycles_active.avg.pct_of_peak_sustained_active",
    "sm__pipe_tensor_cycles_active.avg.pct_of_peak_sustained_elapsed",
    "sm__throughput.avg.pct_of_peak_sustained_elapsed",
    "gpu__compute_memory_throughput.avg.pct_of_peak_sustained_elapsed",
}


def parse_ncu_csv(csv_path: Path | None) -> dict[str, dict[str, float]]:
    """Parse Nsight Compute (`ncu --csv`) output (both standard tall and `--page raw` wide formats).

    Returns `{short_kernel_name: {"dram_pct": ..., "compute_pct": ..., "eta": max/100.0}}`.
    """
    if csv_path is None:
        return {}
    raw_lines = [
        ln for ln in csv_path.read_text(encoding="utf-8", errors="replace").splitlines()
        if ln.strip() and not ln.startswith("==")
    ]
    if not raw_lines:
        return {}

    agg: dict[str, dict[str, list[float]]] = defaultdict(lambda: {"dram": [], "compute": []})
    reader = csv.DictReader(raw_lines)
    fieldnames = reader.fieldnames or []

    def to_pct(val: str | None) -> float | None:
        if not val:
            return None
        cleaned = val.strip().replace("%", "").replace(",", "")
        try:
            num = float(cleaned)
            return num if 0.0 <= num <= 100.0 else None
        except ValueError:
            return None

    is_tall = "Metric Name" in fieldnames and "Metric Value" in fieldnames
    for row in reader:
        raw_kname = row.get("Kernel Name") or row.get("Function Name") or row.get("Name") or ""
        if not raw_kname:
            continue
        kname = short_kernel_name(raw_kname)
        if is_tall:
            mname = (row.get("Metric Name") or "").strip()
            mval = to_pct(row.get("Metric Value"))
            if mval is None:
                continue
            if mname in NCU_DRAM_KEYS:
                agg[kname]["dram"].append(mval)
            elif mname in NCU_COMPUTE_KEYS:
                agg[kname]["compute"].append(mval)
        else:
            for col, val in row.items():
                if not col:
                    continue
                c_clean = col.strip()
                if c_clean in NCU_DRAM_KEYS:
                    v = to_pct(val)
                    if v is not None:
                        agg[kname]["dram"].append(v)
                elif c_clean in NCU_COMPUTE_KEYS:
                    v = to_pct(val)
                    if v is not None:
                        agg[kname]["compute"].append(v)

    out: dict[str, dict[str, float]] = {}
    for kname, vals in agg.items():
        dram_pct = statistics.mean(vals["dram"]) if vals["dram"] else 0.0
        comp_pct = statistics.mean(vals["compute"]) if vals["compute"] else 0.0
        peak_pct = max(dram_pct, comp_pct)
        if vals["dram"] or vals["compute"]:
            out[kname] = {
                "dram_pct": round(dram_pct, 2),
                "compute_pct": round(comp_pct, 2),
                "peak_pct": round(peak_pct, 2),
                "eta": round(min(1.0, max(0.0, peak_pct / 100.0)), 4),
            }
    return out


def match_ncu_entry(kname: str, ncu_map: dict[str, dict[str, float]]) -> dict[str, float] | None:
    if kname in ncu_map:
        return ncu_map[kname]
    for fn, val in ncu_map.items():
        if kname in fn or fn in kname:
            return val
    return None


def resolve_gpu(name: str) -> tuple[str, dict[str, Any]]:
    key = name.lower().strip()
    key = GPU_ALIASES.get(key, key)
    if key not in GPU_PRESETS:
        raise ValueError(f"Unknown --gpu '{name}'. Valid presets: {', '.join(sorted(GPU_PRESETS))}")
    return key, GPU_PRESETS[key]


def short_kernel_name(demangled: str) -> str:
    base = demangled.split("(")[0].strip()
    parts = base.split()
    return parts[-1] if parts else demangled


def compute_sm_occupancy(arch: str, threads: int, regs: int, user_smem_bytes: int) -> dict[str, Any]:
    spec = ARCH_SPECS.get(arch, ARCH_SPECS["sm_120"])
    warps_cta = max(1, math.ceil(max(1, threads) / 32))
    alloc_regs = max(8, math.ceil(max(1, regs) / 8) * 8)
    regs_cta = warps_cta * 32 * alloc_regs
    smem_cta_rsvd = user_smem_bytes + RESERVED_SMEM_PER_CTA

    by_warps = spec["max_warps_sm"] // warps_cta
    by_regs = spec["regs_per_sm"] // regs_cta if regs_cta > 0 else spec["max_ctas_sm"]
    by_smem = (spec["max_smem_sm_kb"] * 1024) // smem_cta_rsvd if smem_cta_rsvd > 0 else spec["max_ctas_sm"]

    ctas = max(1, min(spec["max_ctas_sm"], by_warps, by_regs, max(1, by_smem)))
    needed_smem = ctas * smem_cta_rsvd
    carveout_kb = min((c for c in spec["carveouts_kb"] if c * 1024 >= needed_smem), default=spec["carveouts_kb"][-1])
    l1_kb = spec["l1_smem_kb"] - carveout_kb
    return {
        "ctas_per_sm": ctas,
        "active_warps": ctas * warps_cta,
        "warp_occ_pct": round(100.0 * (ctas * warps_cta) / spec["max_warps_sm"], 1),
        "needed_smem_bytes": needed_smem,
        "carveout_kb": carveout_kb,
        "l1_kb": l1_kb,
    }


def parse_sass_and_resources(binary: str | None, sass_file: str | None, res_file: str | None) -> dict[str, dict[str, Any]]:
    res_text = ""
    sass_text = ""
    if binary:
        res_text = subprocess.check_output(["cuobjdump", "-res-usage", binary], text=True, stderr=subprocess.STDOUT)
        sass_text = subprocess.check_output(["cuobjdump", "-sass", binary], text=True, stderr=subprocess.STDOUT)
    else:
        if res_file:
            res_text = Path(res_file).read_text(encoding="utf-8", errors="replace")
        if sass_file:
            sass_text = Path(sass_file).read_text(encoding="utf-8", errors="replace")

    info: dict[str, dict[str, Any]] = defaultdict(lambda: {
        "regs": 0, "smem_static": 0, "stack": 0, "spill_stores": 0, "spill_loads": 0,
        "call_rel_noinc": 0, "stl_ldl": 0, "odd_ur_ldgsts": 0,
        "plain_fp_mma": 0, "blockscale_mma": 0, "narrow_ldg": 0, "wide_ldg": 0,
        "pdl_ops": 0, "hmma_fp16": 0, "imma_int8": 0, "qmma_fp8": 0, "omma_fp4": 0,
    })

    cur_fn: str | None = None
    for line in res_text.splitlines():
        m_fn = re.search(r"Function\s+([^\s:]+):", line)
        if m_fn:
            cur_fn = m_fn.group(1)
            _ = info[cur_fn]
            continue
        if cur_fn:
            for key, pat in [
                ("regs", r"REG:(\d+)"),
                ("smem_static", r"(?:SHARED|SMEM):(\d+)"),
                ("stack", r"STACK:(\d+)"),
                ("spill_stores", r"SPILL_STORES:(\d+)"),
                ("spill_loads", r"SPILL_LOADS:(\d+)"),
            ]:
                m = re.search(pat, line)
                if m:
                    info[cur_fn][key] = max(info[cur_fn][key], int(m.group(1)))

    cur_fn = None
    odd_ur_re = re.compile(r"LDGSTS.*L2::.*\[UR(\d+)\b")
    instr_re = re.compile(r"/\*\s*[0-9a-fA-F]+\s*\*/\s*(?:@!?U?P\d+\s+)?([A-Z0-9_.]+)(.*);")
    for line in sass_text.splitlines():
        m_hdr = re.search(r"Function\s*:\s*([^\s]+)", line)
        if m_hdr:
            cur_fn = m_hdr.group(1)
            continue
        if not cur_fn:
            continue
        m_ins = instr_re.search(line)
        if not m_ins:
            continue
        op = m_ins.group(1)
        rest = m_ins.group(2)
        d = info[cur_fn]
        if op.startswith("CALL.REL.NOINC"):
            d["call_rel_noinc"] += 1
        if op.startswith("GRIDDEPCONTROL"):
            d["pdl_ops"] += 1
        if op.startswith(("STL", "LDL")):
            d["stl_ldl"] += 1
        m_ur = odd_ur_re.search(op + rest)
        if m_ur and (int(m_ur.group(1)) % 2 == 1):
            d["odd_ur_ldgsts"] += 1
        if op.startswith(("LDG.", "LDGSTS.")):
            if re.search(r"\.(?:[US]?8|[US]?16)(?:\.|$)", op):
                d["narrow_ldg"] += 1
            elif re.search(r"\.(?:128|256)(?:\.|$)", op):
                d["wide_ldg"] += 1
        if "MMA" in op and not op.startswith("MMAC"):
            if op.startswith(("OMMA", "UTCOMMA")) or "FP4" in op or "F4" in op:
                d["omma_fp4"] += 1
                d["blockscale_mma"] += 1
            elif op.startswith(("IMMA", "IGMMA", "UTCIMMA")):
                d["imma_int8"] += 1
            elif op.startswith(("QMMA", "QGMMA", "UTCQMMA")):
                d["qmma_fp8"] += 1
                if "MX" in op or "BLOCK" in op or op.startswith("UTCQMMA"):
                    d["blockscale_mma"] += 1
                else:
                    d["plain_fp_mma"] += 1
            elif op.startswith(("HMMA", "HGMMA", "UTCHMMA")):
                d["hmma_fp16"] += 1
                if "MX" in op or "BLOCK" in op:
                    d["blockscale_mma"] += 1
                else:
                    d["plain_fp_mma"] += 1
    return dict(info)


def infer_kernel_exec_precision(kname: str, sst: dict[str, Any] | None) -> str | None:
    """Infer the active execution operand precision of a compute/bandwidth kernel from SASS + name."""
    kl = kname.lower()
    if sst:
        if sst.get("omma_fp4", 0) > 0:
            return "nvfp4"
        if sst.get("qmma_fp8", 0) > 0:
            return "fp8"
        if sst.get("imma_int8", 0) > 0:
            return "int8"
        if sst.get("hmma_fp16", 0) > 0:
            return "bf16" if "bf16" in kl else "fp16"
    if any(t in kl for t in ("nvfp4", "fp4", "mxf4", "e2m1")):
        return "nvfp4"
    if "flist" in kl or "3bpw" in kl:
        return "flist3"
    if any(t in kl for t in ("fp8", "mxf8", "e4m3", "w8a8_fp8")):
        return "fp8"
    if any(t in kl for t in ("int8", "i8", "q8", "w8a8")):
        return "int8"
    if "bf16" in kl:
        return "bf16"
    if "fp16" in kl or "f16" in kl:
        return "fp16"
    if "fp32" in kl or "f32" in kl:
        return "fp32"
    return None


def parse_nsys_sqlite(
    sqlite_path: Path,
    start_ns: int | None = None,
    end_ns: int | None = None,
    steady_state_auto: bool = True,
) -> dict[str, Any]:
    conn = sqlite3.connect(f"file:{sqlite_path}?mode=ro", uri=True)
    cur = conn.cursor()
    tables = {r[0] for r in cur.execute("SELECT name FROM sqlite_master WHERE type='table'")}
    if "CUPTI_ACTIVITY_KIND_KERNEL" not in tables:
        conn.close()
        raise RuntimeError("No CUPTI_ACTIVITY_KIND_KERNEL table found in SQLite trace.")

    k_cols = {r[1] for r in cur.execute("PRAGMA table_info(CUPTI_ACTIVITY_KIND_KERNEL)")}
    name_col = "demangledName" if "demangledName" in k_cols else "shortName"
    has_str = "StringIds" in tables
    sel_grid = (
        "COALESCE(k.gridX,1)*COALESCE(k.gridY,1)*COALESCE(k.gridZ,1)"
        if {"gridX", "gridY", "gridZ"}.issubset(k_cols) else "1"
    )
    sel_block = (
        "COALESCE(k.blockX,128)*COALESCE(k.blockY,1)*COALESCE(k.blockZ,1)"
        if {"blockX", "blockY", "blockZ"}.issubset(k_cols) else "128"
    )
    sel_stream = "COALESCE(k.streamId, 0)" if "streamId" in k_cols else "0"
    if "graphId" in k_cols:
        sel_graph = "COALESCE(k.graphId, 0)"
    elif "graphNodeId" in k_cols:
        sel_graph = "COALESCE(k.graphNodeId, 0)"
    else:
        sel_graph = "0"

    name_expr = f"COALESCE(s.value, CAST(k.{name_col} AS TEXT))" if has_str else f"CAST(k.{name_col} AS TEXT)"
    join_sql = f"LEFT JOIN StringIds s ON k.{name_col} = s.id" if has_str else ""
    q = f"""
        SELECT {name_expr}, k.start, k.end,
               COALESCE(k.registersPerThread, 0),
               COALESCE(k.staticSharedMemory, 0),
               COALESCE(k.dynamicSharedMemory, 0),
               {sel_grid}, {sel_block}, {sel_stream}, {sel_graph}
        FROM CUPTI_ACTIVITY_KIND_KERNEL k
        {join_sql}
        ORDER BY k.start ASC
    """

    raw_rows = list(cur.execute(q))

    # Feedback #2: Auto-detect steady-state CUDA Graph replay window to exclude one-time startup HtoD/Memset/Prefill!
    win_start = start_ns
    win_end = end_ns
    graph_starts = [int(r[1]) for r in raw_rows if int(r[9] or 0) != 0]
    graph_ends = [int(r[2]) for r in raw_rows if int(r[9] or 0) != 0]
    any_graph_seen = len(graph_starts) > 0
    auto_window_applied = False
    if steady_state_auto and any_graph_seen and win_start is None and win_end is None:
        win_start = min(graph_starts)
        raw_end = max(graph_ends)
        # Include trailing epilogue DtoH / memset immediately following the final graph kernel launch
        avg_graph_dur = max(50_000, (raw_end - win_start) // max(1, len(graph_starts)))
        win_end = raw_end + avg_graph_dur * 2
        auto_window_applied = True

    def in_window(s_val: int, e_val: int) -> tuple[int, int] | None:
        cs = max(s_val, win_start) if win_start is not None else s_val
        ce = min(e_val, win_end) if win_end is not None else e_val
        return (cs, ce) if ce > cs else None

    kernels: dict[str, dict[str, Any]] = defaultdict(lambda: {
        "ns": 0, "count": 0, "regs": 0, "static_smem": 0, "dynamic_smem": 0,
        "grids": Counter(), "threads": 128, "in_graph": 0, "out_graph": 0,
        "durations_ns": [],
    })
    by_stream: dict[int, list[tuple[int, int, str, int]]] = defaultdict(list)
    total_kernel_ns = 0

    for kname, s_ns, e_ns, regs, s_smem, d_smem, grid, threads, stream_id, graph_id in raw_rows:
        clipped = in_window(int(s_ns), int(e_ns))
        if clipped is None:
            continue
        cs, ce = clipped
        dur = max(0, ce - cs)
        sname = short_kernel_name(str(kname))
        total_kernel_ns += dur
        gid = int(graph_id or 0)
        st = kernels[sname]
        st["full_name"] = str(kname)
        st["ns"] += dur
        st["count"] += 1
        st["durations_ns"].append(dur)
        st["regs"] = max(st["regs"], int(regs or 0))
        st["static_smem"] = max(st["static_smem"], int(s_smem or 0))
        st["dynamic_smem"] = max(st["dynamic_smem"], int(d_smem or 0))
        st["grids"][int(grid or 1)] += 1
        st["threads"] = int(threads or 128)
        if gid != 0:
            st["in_graph"] += 1
        else:
            st["out_graph"] += 1
        by_stream[int(stream_id or 0)].append((cs, ce, sname, gid))

    # Detect back-to-back micro-kernel pairs, raw non-graph dispatch gaps, and fragmented multi-graph boundary gaps
    micro_pair_bubbles_ns: Counter[tuple[str, str]] = Counter()
    micro_pair_counts: Counter[tuple[str, str]] = Counter()
    raw_non_graph_launches = 0
    raw_non_graph_gap_ns = 0
    graph_segment_transitions = 0
    graph_boundary_gap_ns = 0

    for _sid, evs in by_stream.items():
        for s_ev, e_ev, _n_ev, g_ev in evs:
            if g_ev == 0:
                raw_non_graph_launches += 1
        for i in range(len(evs) - 1):
            s1, e1, n1, g1 = evs[i]
            s2, e2, n2, g2 = evs[i + 1]
            d1 = e1 - s1
            d2 = e2 - s2
            gap = max(0, s2 - e1)
            if (d1 < 10_000 or d2 < 10_000) and gap <= 50_000:
                micro_pair_bubbles_ns[(n1, n2)] += gap + min(1500, min(d1, d2) // 2)
                micro_pair_counts[(n1, n2)] += 1
            # Host-launch dispatch idle gap between raw non-graph launches (<= 250 us excludes intentional idle waits)
            if g1 == 0 and g2 == 0 and gap <= 250_000:
                raw_non_graph_gap_ns += gap
            # Fragmentation gap between distinct CUDA Graph segments or Graph <-> raw host detours
            if (g1 != g2) and (g1 != 0 or g2 != 0) and gap <= 500_000:
                graph_segment_transitions += 1
                graph_boundary_gap_ns += gap

    memcpy_stats: dict[str, dict[str, Any]] = defaultdict(lambda: {"count": 0, "ns": 0, "bytes": 0})
    if "CUPTI_ACTIVITY_KIND_MEMCPY" in tables:
        kind_map = {1: "HtoD", 2: "DtoH", 8: "DtoD"}
        for ckind, nbytes, s_ns, e_ns in cur.execute("SELECT copyKind, bytes, start, end FROM CUPTI_ACTIVITY_KIND_MEMCPY"):
            clipped = in_window(int(s_ns), int(e_ns))
            if clipped is None:
                continue
            cs, ce = clipped
            raw_dur = max(1, int(e_ns) - int(s_ns))
            frac = (ce - cs) / raw_dur
            lbl = kind_map.get(int(ckind or 0), f"Kind_{ckind}")
            ms = memcpy_stats[lbl]
            ms["count"] += 1
            ms["ns"] += max(0, ce - cs)
            ms["bytes"] += int(round(float(nbytes or 0) * frac))

    memset_stats = {"count": 0, "ns": 0, "bytes": 0}
    if "CUPTI_ACTIVITY_KIND_MEMSET" in tables:
        for nbytes, s_ns, e_ns in cur.execute("SELECT bytes, start, end FROM CUPTI_ACTIVITY_KIND_MEMSET"):
            clipped = in_window(int(s_ns), int(e_ns))
            if clipped is None:
                continue
            cs, ce = clipped
            memset_stats["count"] += 1
            memset_stats["ns"] += max(0, ce - cs)
            memset_stats["bytes"] += int(nbytes or 0)

    conn.close()
    return {
        "total_kernel_ns": total_kernel_ns,
        "any_graph_seen": any_graph_seen,
        "steady_window_ns": (win_start, win_end) if (win_start is not None or win_end is not None) else None,
        "auto_window_applied": auto_window_applied,
        "kernels": dict(kernels),
        "micro_pair_bubbles_ns": micro_pair_bubbles_ns,
        "micro_pair_counts": micro_pair_counts,
        "raw_non_graph_launches": raw_non_graph_launches,
        "raw_non_graph_gap_ns": raw_non_graph_gap_ns,
        "graph_segment_transitions": graph_segment_transitions,
        "graph_boundary_gap_ns": graph_boundary_gap_ns,
        "memcpy": dict(memcpy_stats),
        "memset": memset_stats,
    }


def match_sass_entry(kname: str, sass_map: dict[str, dict[str, Any]]) -> dict[str, Any] | None:
    if kname in sass_map:
        return sass_map[kname]
    for fn, val in sass_map.items():
        if kname in fn or fn in kname:
            return val
    return None


def compute_precision_ceiling_shift(
    kname: str,
    per_step_us: float,
    exec_dt: str,
    target_dt: str,
    gpu: dict[str, Any],
    ncu: dict[str, float] | None,
) -> tuple[float, str]:
    """Compute structural time savings `us/step` from shifting operand/KV data representation `exec_dt -> target_dt`."""
    kl = kname.lower()
    if ncu is not None:
        is_mem_bound = ncu["dram_pct"] >= ncu["compute_pct"]
    else:
        is_mem_bound = any(t in kl for t in ("gemv", "decode", "qsa", "kv", "attn", "moe_decode")) and "prefill" not in kl

    if is_mem_bound:
        b_now = EFFECTIVE_BITS.get(exec_dt, 16.0)
        b_new = EFFECTIVE_BITS.get(target_dt, 4.5)
        if b_new >= b_now:
            return (0.0, "memory_bound")
        # Account for ~88% of kernel time scaling linearly with byte traffic (remaining ~12% fixed address/epilogue overhead)
        frac_saved = (1.0 - (b_new / b_now)) * 0.88
        return (per_step_us * frac_saved, f"memory-bound byte ratio {b_now:.1f}b -> {b_new:.1f}b")
    else:
        tflops_map = gpu.get("tflops", {})
        tf_now = tflops_map.get(exec_dt)
        tf_new = tflops_map.get(target_dt)
        if not tf_now or not tf_new or tf_new <= tf_now:
            return (0.0, "compute_bound")
        frac_saved = (1.0 - (tf_now / tf_new)) * 0.85
        return (per_step_us * frac_saved, f"compute-bound TC rate {tf_now:.0f} -> {tf_new:.0f} TFLOPS")


def build_findings(
    nsys: dict[str, Any] | None,
    sass_map: dict[str, dict[str, Any]],
    gpu_key: str,
    gpu: dict[str, Any],
    steps: int,
    ncu_map: dict[str, dict[str, float]] | None = None,
    saturation_pct: float = DEFAULT_SATURATION_PCT,
    src_profile: dict[str, Any] | None = None,
    target_precision: str = "nvfp4",
) -> tuple[list[dict[str, Any]], list[dict[str, Any]]]:
    findings: list[dict[str, Any]] = []
    saturated_skipped: list[dict[str, Any]] = []
    ncu_data = ncu_map or {}
    source_prof = src_profile or {"roles": {"default": "bf16"}, "protected_modules": [], "detected_from": []}
    arch = gpu["arch"]
    sms = gpu["sms"]
    norm_steps = max(1, steps)
    tgt_dt = target_precision.lower().strip()

    kernels = nsys["kernels"] if nsys else {}
    # Also ensure SASS-only audits work even before an Nsys trace is provided
    all_knames = sorted(set(kernels.keys()) | set(sass_map.keys()))

    for kname in all_knames:
        kst = kernels.get(kname)
        sst = match_sass_entry(kname, sass_map)
        ncu = match_ncu_entry(kname, ncu_data)
        total_us = (kst["ns"] / 1000.0) if kst else 0.0
        per_step_us = total_us / norm_steps
        calls = kst["count"] if kst else 0
        eta = ncu["eta"] if ncu else None
        pure_slack_us = (per_step_us * (1.0 - eta)) if (eta is not None and kst) else None

        regs = (kst["regs"] if kst and kst["regs"] > 0 else (sst["regs"] if sst else 32))
        s_smem = (kst["static_smem"] if kst and kst["static_smem"] > 0 else (sst["smem_static"] if sst else 0))
        d_smem = kst["dynamic_smem"] if kst else 0
        user_smem = s_smem + d_smem
        threads = kst["threads"] if kst else 128
        occ = compute_sm_occupancy(arch, threads, regs, user_smem)

        # Rule 0 (Feedback #4): P0 HostPinned / UVA PCIe Spill Bimodal Latency Outlier Detector!
        if kst and len(kst.get("durations_ns", [])) >= 8:
            durs = sorted(kst["durations_ns"])
            p25_ns = max(1, durs[len(durs) // 4])
            slow_outliers = [d for d in durs if d >= p25_ns * 4 and (d - p25_ns) >= 20_000]
            # If a subset of layer launches (5%..75%) take >= 4x longer than resident launches, it's a VRAM->HostPinned spill cliff!
            if slow_outliers and (0.04 <= len(slow_outliers) / len(durs) <= 0.80):
                excess_us = (sum(d - p25_ns for d in slow_outliers) / 1000.0) / norm_steps
                if excess_us >= 5.0:
                    max_us = max(slow_outliers) / 1000.0
                    fast_us = p25_ns / 1000.0
                    findings.append({
                        "tier": "P0_BLOCKER",
                        "category": "HOST_PINNED_PCIE_SPILL_OUTLIER",
                        "target": kname,
                        "est_save_us_per_step": round(excess_us, 2),
                        "evidence": (
                            f"{len(slow_outliers)}/{len(durs)} launches spike to up to {max_us:.1f} us vs resident p25={fast_us:.1f} us "
                            f"({max_us/fast_us:.1f}x bimodal slowdown; ~{excess_us:.1f} us/step PCIe/UVA spill penalty)"
                        ),
                        "prescription": (
                            "Eliminate HostPinned/UVA PCIe read spill: audit per-layer VRAM budget sizing (avoid worst-case layer over-estimation), "
                            "pack cold KV/Engram out of VRAM, or enable Bevy async HtoD runahead expert caching so all active layers run VRAM-resident."
                        ),
                    })

        # Rule 1: P0 Register Spills / Un-inlined CALL.REL.NOINC / Odd-UR LDGSTS
        if sst:
            has_spill = sst["stack"] > 0 or sst["spill_stores"] > 0 or sst["stl_ldl"] > 0
            has_call = sst["call_rel_noinc"] > 0
            has_odd_ur = sst["odd_ur_ldgsts"] > 0
            if has_spill or has_call or has_odd_ur:
                issues = []
                if has_spill:
                    issues.append(f"STACK={sst['stack']}B / STL+LDL={sst['stl_ldl']}")
                if has_call:
                    issues.append(f"CALL.REL.NOINC={sst['call_rel_noinc']}")
                if has_odd_ur:
                    issues.append(f"ODD_UR_LDGSTS={sst['odd_ur_ldgsts']} (CUDA 13 illegal-instr hazard)")
                save_est = pure_slack_us if pure_slack_us is not None else max(per_step_us * 0.30, 5.0)
                findings.append({
                    "tier": "P0_BLOCKER",
                    "category": "SASS_SPILL_OR_ILLEGAL_HAZARD",
                    "target": kname,
                    "est_save_us_per_step": round(save_est, 2),
                    "evidence": f"{', '.join(issues)} (regs={regs}, total={total_us:.1f} us across {calls} calls)",
                    "prescription": (
                        "Eliminate register spills (`#pragma unroll` local arrays / shrink register tile), "
                        "replace libm calls with inline PTX (`ex2.approx.ftz.f32`/`rcp.approx.ftz.f32`), "
                        "and replace `cp.async...L2::cache_hint` with `ld.global.nc` to avoid odd-UR miscompile."
                    ),
                })

        # Structural Axis A: Precision / Data-Representation Ceiling Shift (evaluated EVEN ON >=85% SATURATED KERNELS!)
        exec_dt = infer_kernel_exec_precision(kname, sst)
        kl_check = kname.lower()
        is_weight_or_kv_heavy = (
            any(t in kl_check for t in ("gemm", "gemv", "moe", "expert", "qsa", "attn", "kv", "linear", "proj", "head", "up", "down", "gate"))
            or bool(sst and (sst["plain_fp_mma"] + sst["blockscale_mma"] + sst["imma_int8"] > 0))
        )
        if exec_dt and is_weight_or_kv_heavy and exec_dt != tgt_dt and (kst is None or per_step_us >= 2.0):
            src_dt, is_prot = resolve_kernel_source_precision(kname, source_prof)
            gate_info = derive_precision_gate(src_dt, exec_dt, tgt_dt, is_protected=is_prot)
            base_us = per_step_us if kst else 20.0
            shift_save_us, regime_desc = compute_precision_ceiling_shift(kname, base_us, exec_dt, tgt_dt, gpu, ncu)
            # Also handle requested upcast analysis (e.g. `--target-precision fp8` when `exec_dt == nvfp4` for Prefill FP8 TC path)
            if shift_save_us >= 1.5 or (src_dt != exec_dt and tgt_dt == src_dt and base_us >= 2.0):
                if shift_save_us < 1.5:
                    shift_save_us = base_us * 0.25
                cat_name = (
                    "SOURCE_NATIVE_PRECISION_RESTORE"
                    if gate_info["track"] == "LOSSLESS_0ULP"
                    else f"STRUCTURAL_PRECISION_SHIFT_TO_{tgt_dt.upper()}"
                )
                findings.append({
                    "tier": "P1_HIGH",
                    "track": gate_info["track"],
                    "category": cat_name,
                    "target": kname,
                    "est_save_us_per_step": round(shift_save_us, 2),
                    "precision_transition": {"source": src_dt, "current_exec": exec_dt, "target": tgt_dt},
                    "precision_gate": gate_info,
                    "evidence": (
                        f"Executes in `{exec_dt.upper()}` ({base_us:.1f} us/step"
                        + (f", eta={100*eta:.1f}%" if eta is not None else "")
                        + f") while master source data is `{src_dt.upper()}`; shifting `{exec_dt.upper()} -> {tgt_dt.upper()}` lowers physical floor via {regime_desc}"
                    ),
                    "prescription": (
                        f"Convert `{kname}` data/compute path from `{exec_dt.upper()}` to `{tgt_dt.upper()}`. "
                        f"Mandatory Gate: {gate_info['gate_summary']}"
                    ),
                })

        # Structural Axis C: Standalone Quantize / Dequantize / Cast / Pack / Transpose Pass Elimination
        is_standalone_conv = (
            any(t in kl_check for t in ("dequant", "quant_act", "prequant", "repack", "transpose", "cast_fp", "upcast", "pack_kv"))
            and not any(t in kl_check for t in ("gemm", "gemv", "attn", "moe"))
        )
        if kst and is_standalone_conv and per_step_us >= 1.5:
            src_dt, _ = resolve_kernel_source_precision(kname, source_prof)
            findings.append({
                "tier": "P1_HIGH",
                "track": "LOSSLESS_0ULP",
                "category": "STRUCTURAL_ELIMINATE_CONVERSION_PASS",
                "target": kname,
                "est_save_us_per_step": round(per_step_us * 0.90, 2),
                "precision_gate": {
                    "track": "LOSSLESS_0ULP",
                    "gate_type": "EXACT_0ULP_VS_SOURCE",
                    "reference_precision": src_dt,
                    "max_kld_delta": 0.0,
                    "gate_summary": f"In-place fusion must preserve `0-ULP` parity against `{src_dt.upper()}` source.",
                },
                "evidence": f"Standalone data-conversion kernel consumes {per_step_us:.1f} us/step + extra DRAM round-trip ({calls} calls)",
                "prescription": f"Eliminate standalone `{kname}` by fusing conversion/packing in-register into the producer epilogue or consumer prologue (`0-ULP`).",
            })

        # Roofline Saturation Gate: automatically skip internal micro-tuning on >= 85% saturated kernels!
        if ncu is not None and ncu["peak_pct"] >= saturation_pct:
            saturated_skipped.append({
                "target": kname,
                "per_step_us": round(per_step_us, 2),
                "dram_pct": ncu["dram_pct"],
                "compute_pct": ncu["compute_pct"],
                "eta": ncu["eta"],
                "remaining_slack_us": round(pure_slack_us or 0.0, 2),
                "reason": f"Near physical Roofline ({ncu['peak_pct']:.1f}% >= {saturation_pct:.1f}%): skip internal micro-tuning",
            })
            continue

        specific_emitted = False

        # Rule 2: P1 Consumer GeForce 0.5x Plain FP8/FP16->FP32 MMA Cap
        if sst and gpu.get("geforce_half_plain_mma") and sst["plain_fp_mma"] > 0 and sst["blockscale_mma"] == 0:
            if kst is None or per_step_us >= 1.0:
                save_est = pure_slack_us if pure_slack_us is not None else max(per_step_us * 0.42, 10.0)
                findings.append({
                    "tier": "P1_HIGH",
                    "category": "GEFORCE_HALF_RATE_PLAIN_MMA",
                    "target": kname,
                    "est_save_us_per_step": round(save_est, 2),
                    "evidence": (
                        f"Consumer GeForce ({gpu_key}) runs plain HMMA/QMMA ({sst['plain_fp_mma']} ops) at 0.5x rate "
                        f"(current={per_step_us:.1f} us/step"
                        + (f", eta={100*eta:.1f}%, Slack={pure_slack_us:.1f} us/step)" if eta is not None else ")")
                    ),
                    "prescription": (
                        "Switch plain FP8/FP16->FP32 MMA to Blackwell block-scaled "
                        "`.kind::mxf8f6f4.block_scale.scale_vec::1X...ue8m0` with unity scale `0x7Fu` (`1.0`) for ~1.99x throughput (`0-ULP`)."
                    ),
                })
                specific_emitted = True

        # Rule 3 (Feedback #3): SM120 64 KiB SMEM/SM Cliff — separate L1-sensitive TC GEMM/Attn vs weight-streaming B=1 SIMT GEMV!
        if arch == "sm_120" and occ["needed_smem_bytes"] > 65536 and (kst is None or per_step_us >= 1.0):
            target_per_cta = (65536 // occ["ctas_per_sm"]) - RESERVED_SMEM_PER_CTA
            excess_per_cta = max(1, user_smem - target_per_cta)
            k_low = kname.lower()
            has_tc_mma = bool(sst and (sst["plain_fp_mma"] + sst["blockscale_mma"] > 0))
            is_attn_like = any(tok in k_low for tok in ("attn", "qsa", "flash", "mha", "gqa", "prefill", "gemm"))
            is_streaming_gemv = ("gemv" in k_low) or (sst is not None and not has_tc_mma and not is_attn_like)

            if is_streaming_gemv:
                cliff_tier = "P2_MEDIUM"
                cliff_cat = "SM120_64KB_SMEM_CLIFF_STREAMING_GEMV"
                save_est = (pure_slack_us * 0.25) if pure_slack_us is not None else max(per_step_us * 0.03, 1.0)
                l1_note = " (weight-streaming SIMT GEMV: low L1 reuse sensitivity unless 2-CTA occupancy unlocks latency hiding)"
            else:
                cliff_tier = "P1_HIGH"
                cliff_cat = "SM120_64KB_SMEM_CLIFF"
                save_est = pure_slack_us if pure_slack_us is not None else max(per_step_us * 0.18, 3.0)
                l1_note = ""

            findings.append({
                "tier": cliff_tier,
                "category": cliff_cat,
                "target": kname,
                "est_save_us_per_step": round(save_est, 2),
                "evidence": (
                    f"user_smem={user_smem} B (+1024 B rsvd) x {occ['ctas_per_sm']} CTA/SM = {occ['needed_smem_bytes']} B "
                    f"-> triggers 100 KiB carveout, slashing L1 cache from 64 KiB to {occ['l1_kb']} KiB (-56%){l1_note}"
                    + (f"; eta={100*eta:.1f}%, Slack={pure_slack_us:.1f} us/step" if eta is not None else "")
                ),
                "prescription": (
                    f"Shrink per-CTA shared memory by at least {excess_per_cta} bytes (down to <= {target_per_cta} B user SMEM) "
                    "to stay within the 64 KiB carveout (restoring 64 KiB L1 / 2-CTA residency), or bypass L1 on streaming tiles."
                ),
            })
            specific_emitted = True

        if not kst or per_step_us < 1.0:
            continue

        # Rule 5: P1 Hot Kernel Left Outside CUDA Graph
        if nsys and nsys["any_graph_seen"] and kst["out_graph"] > 0 and kst["in_graph"] == 0 and calls >= norm_steps:
            findings.append({
                "tier": "P1_HIGH",
                "category": "OUTSIDE_CUDA_GRAPH",
                "target": kname,
                "est_save_us_per_step": round((calls / norm_steps) * 2.0, 2),
                "evidence": f"{calls} raw host launches ({kst['out_graph']} outside graph) while sibling kernels run inside CUDA Graphs",
                "prescription": "Capture this kernel inside the pre-captured decode/verify CUDA Graph (move dynamic host scalars to device-resident graph metadata).",
            })
            specific_emitted = True

        # Rule 7: P2 SKU Wave-Quantization Tail Bubble (e.g. 82 SMs on PRO 4500, 70 SMs on 5070 Ti)
        dom_grid, _ = kst["grids"].most_common(1)[0]
        wave_cap = sms * occ["ctas_per_sm"]
        if dom_grid > wave_cap:
            waves = dom_grid / wave_cap
            ceil_waves = math.ceil(waves)
            wave_eff = waves / ceil_waves
            tail_frac = waves - math.floor(waves)
            if 0.0 < tail_frac <= 0.30 and wave_eff < 0.82 and per_step_us >= 4.0:
                save_us = pure_slack_us if pure_slack_us is not None else per_step_us * (1.0 - wave_eff) * 0.75
                findings.append({
                    "tier": "P1_HIGH" if pure_slack_us is not None else "P2_MEDIUM",
                    "category": "WAVE_QUANTIZATION_TAIL",
                    "target": kname,
                    "est_save_us_per_step": round(save_us, 2),
                    "evidence": (
                        f"grid={dom_grid} CTAs on {gpu_key} ({sms} SMs x {occ['ctas_per_sm']} CTA/SM = {wave_cap}/wave) "
                        f"= {waves:.2f} waves (wave efficiency {100*wave_eff:.1f}%, final wave uses only {100*tail_frac:.1f}% of SMs)"
                    ),
                    "prescription": (
                        f"Adapt tile count / persistent tile-queue (`grid = {sms} * {occ['ctas_per_sm']}`) via runtime `DeviceFingerprint.sm_count` "
                        "while keeping reduction order shape-only (`0-ULP`)."
                    ),
                })
                specific_emitted = True

        # Rule 8: P2 Narrow 8/16-bit Global Loads Dominating Vectorized LDG.128
        if sst and sst["narrow_ldg"] > max(8, sst["wide_ldg"] * 2) and per_step_us >= 3.0:
            save_us = pure_slack_us if pure_slack_us is not None else per_step_us * 0.15
            findings.append({
                "tier": "P1_HIGH" if pure_slack_us is not None else "P2_MEDIUM",
                "category": "NARROW_GLOBAL_LOADS",
                "target": kname,
                "est_save_us_per_step": round(save_us, 2),
                "evidence": f"SASS narrow 8/16-bit LDG={sst['narrow_ldg']} vs vectorized 128/256-bit LDG={sst['wide_ldg']} ({per_step_us:.1f} us/step)",
                "prescription": "Vectorize global memory reads to 16-byte (`uint4` / `LDG.E.128`) and repack unaligned AoS quantized blocks into 128B-aligned Planar SoA.",
            })
            specific_emitted = True

        # Rule 9: Pure Unexplained Physical Roofline Slack `Slack = Nsys_us * (1 - eta)` on Unsaturated Kernel!
        if ncu is not None and pure_slack_us is not None and not specific_emitted and pure_slack_us >= 1.5:
            dom_pipe = "DRAM-latency/stall" if ncu["dram_pct"] >= ncu["compute_pct"] else "Compute/pipeline-stall"
            findings.append({
                "tier": "P1_HIGH",
                "category": "UNSATURATED_ROOFLINE_SLACK",
                "target": kname,
                "est_save_us_per_step": round(pure_slack_us, 2),
                "evidence": (
                    f"Nsys={per_step_us:.1f} us/step x (1 - eta={eta:.3f}) -> Slack={pure_slack_us:.1f} us/step "
                    f"(DRAM={ncu['dram_pct']:.1f}%, Compute/TC={ncu['compute_pct']:.1f}% < {saturation_pct:.0f}% ceiling; {dom_pipe})"
                ),
                "prescription": (
                    "Close physical Roofline gap: overlap global loads via multi-stage `cp.async`/TMA software pipelining, "
                    "eliminate shared-memory bank conflicts (XOR swizzle), and check warp stall reasons (`ncu --set full`)."
                ),
            })

    # Structural Axis B: Whole-Loop CUDA Graph Capture & Fragmented Multi-Graph Consolidation
    if nsys:
        if not nsys["any_graph_seen"] and nsys["raw_non_graph_launches"] >= max(8, norm_steps * 4):
            launches_per_step = nsys["raw_non_graph_launches"] / norm_steps
            measured_gap_us = (nsys["raw_non_graph_gap_ns"] / 1000.0) / norm_steps
            # Graph replay saves ~80% of host-launch inter-kernel gaps + ~0.8 us/node driver dispatch overhead
            graph_save_us = measured_gap_us * 0.80 + launches_per_step * 0.8
            if graph_save_us >= 3.0:
                findings.append({
                    "tier": "P1_HIGH",
                    "track": "LOSSLESS_0ULP",
                    "category": "STRUCTURAL_CUDA_GRAPH_CAPTURE",
                    "target": f"whole_step_loop ({launches_per_step:.0f} raw launches/step)",
                    "est_save_us_per_step": round(graph_save_us, 2),
                    "evidence": (
                        f"0% CUDA Graph coverage: {nsys['raw_non_graph_launches']} raw host launches "
                        f"({launches_per_step:.1f}/step) with {measured_gap_us:.1f} us/step measured inter-kernel host dispatch idle gaps"
                    ),
                    "prescription": (
                        "Capture the steady-state decode/verify step into a pre-captured CUDA Graph "
                        "(store dynamic positions/routing pointers in fixed device-resident metadata buffers; `0-ULP`)."
                    ),
                })
        elif nsys["any_graph_seen"] and (nsys["graph_segment_transitions"] / norm_steps) >= 2.0:
            trans_per_step = nsys["graph_segment_transitions"] / norm_steps
            b_gap_us = (nsys["graph_boundary_gap_ns"] / 1000.0) / norm_steps
            cons_save_us = b_gap_us * 0.85 + trans_per_step * 1.2
            if cons_save_us >= 2.0:
                findings.append({
                    "tier": "P1_HIGH",
                    "track": "LOSSLESS_0ULP",
                    "category": "STRUCTURAL_CUDA_GRAPH_CONSOLIDATION",
                    "target": f"fragmented_graphs ({trans_per_step:.1f} transitions/step)",
                    "est_save_us_per_step": round(cons_save_us, 2),
                    "evidence": (
                        f"Step execution splits across {trans_per_step:.1f} graph/host boundaries per step "
                        f"with {b_gap_us:.1f} us/step boundary drain+relaunch gaps"
                    ),
                    "prescription": (
                        "Consolidate fragmented sub-graphs and intervening host/raw detours into a single end-to-end CUDA Graph "
                        "(replace mid-step host DtoH syncs with device-side metadata / mapped pinned writes; `0-ULP`)."
                    ),
                })

    #Rule 4 (Feedback #1): P1 Back-to-Back Micro-Kernel Launch Storm — skip edges already using SASS GRIDDEPCONTROL (PDL)!
    if nsys:
        for (k1, k2), b_ns in nsys["micro_pair_bubbles_ns"].most_common(12):
            s1 = match_sass_entry(k1, sass_map)
            s2 = match_sass_entry(k2, sass_map)
            if s1 and s2 and s1.get("pdl_ops", 0) > 0 and s2.get("pdl_ops", 0) > 0:
                # Edge already launches with Blackwell PDL overlap; do not waste ABBA cycles re-proposing PDL!
                continue
            cnt = nsys["micro_pair_counts"][(k1, k2)]
            save_us = (b_ns / 1000.0) / norm_steps
            if cnt >= max(4, norm_steps // 2) and save_us >= 1.5:
                findings.append({
                    "tier": "P1_HIGH",
                    "category": "MICRO_KERNEL_FUSION_OR_PDL",
                    "target": f"{k1} -> {k2}",
                    "est_save_us_per_step": round(save_us, 2),
                    "evidence": f"Non-PDL back-to-back micro-kernel edge executed {cnt} times (~{save_us:.1f} us/step launch+drain bubble)",
                    "prescription": (
                        f"Fuse `{k1}` directly into `{k2}` (register/SMEM producer-consumer fusion) or enable Blackwell PDL "
                        "(`cudaGridDependencySynchronize` / `GRIDDEPCONTROL` with static weight preload before `pdl_wait()`)."
                    ),
                })

        # Rule 6: P2 Repeated Memset / DtoD / Large DtoH in Hot Loop
        ms = nsys["memset"]
        if ms["count"] >= norm_steps and (ms["ns"] / 1000.0 / norm_steps) >= 1.0:
            m_us = (ms["ns"] / 1000.0) / norm_steps
            findings.append({
                "tier": "P2_MEDIUM",
                "category": "REPEATED_MEMSET_IN_HOT_PATH",
                "target": "cudaMemsetAsync",
                "est_save_us_per_step": round(m_us * 0.85, 2),
                "evidence": f"{ms['count']} memset calls ({ms['bytes']/1e6:.2f} MB total, {m_us:.1f} us/step)",
                "prescription": "Eliminate per-step `cudaMemsetAsync` by zeroing accumulators inside the producer/epilogue kernel or using generation counters.",
            })

        for kind, label_cat, advice in [
            ("DtoD", "REPEATED_DTOD_MEMCPY", "Eliminate intermediate `DtoD` buffer copies via in-place layout, pointer ping-pong swapping, or fused epilogue writes."),
            ("DtoH", "EXCESSIVE_DTOH_TRANSFER", "Keep sampling/argmax on GPU and copy only 4–64 bytes of token IDs into device-mapped pinned memory (avoid copying full logits)."),
        ]:
            mc = nsys["memcpy"].get(kind)
            if not mc:
                continue
            c_us = (mc["ns"] / 1000.0) / norm_steps
            avg_b = mc["bytes"] / max(1, mc["count"])
            if mc["count"] >= norm_steps and (c_us >= 1.5 or (kind == "DtoH" and avg_b > 4096)):
                findings.append({
                    "tier": "P2_MEDIUM",
                    "category": label_cat,
                    "target": f"cudaMemcpy({kind})",
                    "est_save_us_per_step": round(max(c_us * 0.80, 2.0), 2),
                    "evidence": f"{mc['count']} {kind} copies (avg {avg_b:.0f} B/copy, {c_us:.1f} us/step)",
                    "prescription": advice,
                })

    for f in findings:
        f.setdefault("track", "LOSSLESS_0ULP")
        f.setdefault("precision_gate", {
            "track": "LOSSLESS_0ULP",
            "gate_type": "EXACT_0ULP",
            "reference_precision": source_prof.get("roles", {}).get("default", "bf16"),
            "max_kld_delta": 0.0,
            "gate_summary": "Require `0-ULP` bit-exact greedy parity.",
        })
    findings.sort(key=lambda x: (0 if x["track"] == "LOSSLESS_0ULP" else 1, TIER_ORDER[x["tier"]], -x["est_save_us_per_step"], x["target"]))
    for idx, f in enumerate(findings, 1):
        f["id"] = f"OPT_{idx:02d}"
        f["status"] = "PENDING"
        f["history"] = []
    return findings, saturated_skipped


def infer_steps(nsys: dict[str, Any] | None, explicit_steps: int | None) -> int:
    if explicit_steps and explicit_steps > 0:
        return explicit_steps
    if not nsys or not nsys["kernels"]:
        return 1
    # Heuristic: decode/verify traces have many per-layer calls (40*steps) and per-step calls (steps)
    counts = sorted(v["count"] for v in nsys["kernels"].values() if v["count"] > 0)
    return counts[len(counts) // 2] if counts else 1


def cmd_scan(args: argparse.Namespace) -> int:
    gpu_key, gpu = resolve_gpu(args.gpu)
    start_ns = getattr(args, "start_ns", None)
    end_ns = getattr(args, "end_ns", None)
    steady_auto = not getattr(args, "no_steady_state_auto", False)
    nsys = parse_nsys_sqlite(Path(args.sqlite), start_ns=start_ns, end_ns=end_ns, steady_state_auto=steady_auto) if args.sqlite else None
    sass_map = parse_sass_and_resources(args.binary, args.sass_file, args.res_file)
    ncu_map = parse_ncu_csv(Path(args.ncu_csv)) if getattr(args, "ncu_csv", None) else {}
    if not nsys and not sass_map:
        print("Error: provide --sqlite and/or (--binary | --sass-file / --res-file).", file=sys.stderr)
        return 1

    w_dir = Path(args.weights_dir) if getattr(args, "weights_dir", None) else None
    src_prof = inspect_source_precision(w_dir, getattr(args, "source_precision", None))
    tgt_prec = getattr(args, "target_precision", None) or "nvfp4"

    steps = infer_steps(nsys, args.steps)
    sat_pct = getattr(args, "saturation_pct", DEFAULT_SATURATION_PCT)
    items, saturated_skipped = build_findings(
        nsys, sass_map, gpu_key, gpu, steps,
        ncu_map=ncu_map, saturation_pct=sat_pct,
        src_profile=src_prof, target_precision=tgt_prec,
    )

    ledger = {
        "created_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "gpu": gpu_key,
        "arch": gpu["arch"],
        "sms": gpu["sms"],
        "steps_normalized": steps,
        "saturation_pct": sat_pct,
        "source_precision_profile": src_prof,
        "target_precision": tgt_prec,
        "plateau_limit": args.plateau_limit,
        "consecutive_noise_rejections": 0,
        "total_kernel_us_per_step": round((nsys["total_kernel_ns"] / 1000.0) / steps, 2) if nsys else None,
        "steady_window_ns": nsys.get("steady_window_ns") if nsys else None,
        "auto_window_applied": nsys.get("auto_window_applied", False) if nsys else False,
        "saturated_skipped": saturated_skipped,
        "items": items,
    }
    ledger_path = Path(args.ledger)
    ledger_path.write_text(json.dumps(ledger, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

    if args.json:
        print(json.dumps(ledger, ensure_ascii=False, indent=2))
    else:
        print(f"=== CUDA_NEXT SCAN COMPLETE ({gpu_key}, {gpu['sms']} SMs, steps={steps}) ===")
        print(f"Master Source Precision: {src_prof['roles']} (protected={len(src_prof['protected_modules'])})")
        if saturated_skipped:
            print(f"Skipped intra-kernel tuning on {len(saturated_skipped)} near-Roofline kernels (>={sat_pct:.0f}%):")
            for sk in saturated_skipped:
                print(f"  [SKIP_SATURATED] {sk['target']} ({sk['per_step_us']:.1f} us/step, eta={100*sk['eta']:.1f}%, slack={sk['remaining_slack_us']:.1f} us)")
        print(f"Ledger saved: {ledger_path} ({len(items)} items: lossless + structural ceiling shifts)")
        for it in items[:10]:
            trk = "0-ULP" if it.get("track") == "LOSSLESS_0ULP" else f"KLD<={it['precision_gate']['max_kld_delta']}"
            print(f"  [{it['id']}] {it['tier']:10} | {trk:11} | ~{it['est_save_us_per_step']:6.1f} us/step | {it['category']:36} | {it['target']}")
        print("\nRun `cuda_next.py next --ledger " + str(ledger_path) + "` to get your single next assignment.")
    return 0


def pick_next_item(ledger: dict[str, Any], allow_precision_shift: bool = False) -> tuple[str, dict[str, Any] | None]:
    if ledger.get("consecutive_noise_rejections", 0) >= ledger.get("plateau_limit", 3):
        return ("STOP_PLATEAU_REACHED", None)

    def eligible(it: dict[str, Any]) -> bool:
        return allow_precision_shift or (it.get("track", "LOSSLESS_0ULP") == "LOSSLESS_0ULP")

    for it in ledger.get("items", []):
        if it["status"] == "IN_PROGRESS" and eligible(it):
            return ("ACTION_REQUIRED", it)
    for it in ledger.get("items", []):
        if it["status"] == "PENDING" and eligible(it):
            return ("ACTION_REQUIRED", it)

    if not allow_precision_shift:
        has_shift = any(
            it["status"] in {"PENDING", "IN_PROGRESS"} and it.get("track") == "STRUCTURAL_PRECISION_SHIFT"
            for it in ledger.get("items", [])
        )
        if has_shift:
            return ("STOP_LOSSLESS_EXHAUSTED_PRECISION_SHIFTS_AVAILABLE", None)
    return ("STOP_ALL_ITEMS_EXHAUSTED", None)


def cmd_next(args: argparse.Namespace) -> int:
    ledger_path = Path(args.ledger)
    ledger = json.loads(ledger_path.read_text(encoding="utf-8"))
    allow_shift = bool(getattr(args, "allow_precision_shift", False))
    state, item = pick_next_item(ledger, allow_precision_shift=allow_shift)

    if item is not None and item["status"] == "PENDING":
        item["status"] = "IN_PROGRESS"
        ledger_path.write_text(json.dumps(ledger, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

    payload = {"directive": state, "gpu": ledger["gpu"], "item": item}
    if args.json:
        print(json.dumps(payload, ensure_ascii=False, indent=2))
        return 0

    if item is None:
        print(f"=== DIRECTIVE: {state} ===")
        if state == "STOP_LOSSLESS_EXHAUSTED_PRECISION_SHIFTS_AVAILABLE":
            print("All 0-ULP lossless items are done. Pass `--allow-precision-shift` to work on source-anchored KLD-gated precision shifts.")
        else:
            print("Stop modifying kernels. Export `cuda_next.py status --ledger " + str(ledger_path) + "` into your benchmark report.")
        return 0

    pg = item.get("precision_gate", {})
    print(f"=== NEXT SINGLE CUDA ACTION [{item['id']}] ({item['tier']} | {item.get('track', 'LOSSLESS_0ULP')}) ===")
    print(f"Target       : {item['target']}")
    print(f"Category     : {item['category']}")
    print(f"Est. Gain    : ~{item['est_save_us_per_step']} us/step on {ledger['gpu']} ({ledger['sms']} SMs)")
    print(f"Evidence     : {item['evidence']}")
    print(f"Prescription : {item['prescription']}")
    print(f"Accuracy Gate: {pg.get('gate_summary', 'Require 0-ULP bit-exact parity.')}")
    print("Guardrails   : Change ONLY this 1 lever. Maintain `STACK: 0` and `0` `CALL.REL.NOINC`.")
    print(f"Next Step    : Implement fix, then run `cuda_next.py verify --ledger {ledger_path} --item-id {item['id']} ...`")
    return 0


def run_metric_cmd(cmd: str, rx: re.Pattern[str] | None) -> float:
    t0 = time.perf_counter()
    proc = subprocess.run(cmd, shell=True, text=True, capture_output=True)
    dt = time.perf_counter() - t0
    if proc.returncode != 0:
        raise RuntimeError(f"Command failed (rc={proc.returncode}): {cmd}\n{proc.stderr[:300]}")
    if rx is None:
        return dt
    m = rx.search(proc.stdout + "\n" + proc.stderr)
    if not m:
        raise RuntimeError(f"Metric regex did not match output of: {cmd}")
    return float(m.group(1))


def parse_float_list(raw: str) -> list[float]:
    return [float(x.strip()) for x in raw.split(",") if x.strip()]


def cmd_verify(args: argparse.Namespace) -> int:
    ledger_path = Path(args.ledger)
    ledger = json.loads(ledger_path.read_text(encoding="utf-8"))

    target_item = None
    for it in ledger["items"]:
        if (args.item_id and it["id"] == args.item_id) or (not args.item_id and it["status"] == "IN_PROGRESS"):
            target_item = it
            break
    if target_item is None:
        print("Error: no matching IN_PROGRESS item found; pass --item-id.", file=sys.stderr)
        return 1

    # 1. Enforce source-anchored precision / KLD gate BEFORE performance acceptance!
    pg = target_item.get("precision_gate") or {"max_kld_delta": 0.0, "reference_precision": "bf16"}
    max_kld = float(pg.get("max_kld_delta", 0.0))
    ref_prec = str(pg.get("reference_precision", "bf16")).upper()
    kld_delta = getattr(args, "kld_delta", None)

    if target_item.get("track") == "STRUCTURAL_PRECISION_SHIFT" and kld_delta is None:
        print(
            f"Error: item {target_item['id']} is a STRUCTURAL_PRECISION_SHIFT anchored to `{ref_prec}` master data "
            f"(max_kld_delta <= {max_kld}); you MUST measure and pass `--kld-delta <val>`.",
            file=sys.stderr,
        )
        return 1

    if kld_delta is not None and float(kld_delta) > max_kld:
        target_item["status"] = "REJECTED_KLD_EXCEEDED"
        rec_kld = {
            "decision": "REVERT_KLD_EXCEEDED",
            "kld_delta": float(kld_delta),
            "max_kld_delta": max_kld,
            "reference_precision": ref_prec,
        }
        target_item["measured_result"] = rec_kld
        target_item["history"].append(rec_kld)
        ledger_path.write_text(json.dumps(ledger, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        if args.json:
            print(json.dumps({"item_id": target_item["id"], **rec_kld}, ensure_ascii=False, indent=2))
        else:
            print(
                f"VERIFY FAIL [{target_item['id']}]: ΔKLD={kld_delta} exceeds `{ref_prec}` source-anchored limit "
                f"({max_kld}) -> REVERT IMMEDIATELY."
            )
        return 1

    # 2. Optional 0-ULP / sanitizer parity check
    if args.parity_cmd:
        proc = subprocess.run(args.parity_cmd, shell=True, text=True, capture_output=True)
        if proc.returncode != 0:
            target_item["status"] = "REJECTED_PARITY_FAIL"
            target_item["history"].append({"decision": "REVERT_PARITY_FAIL", "detail": proc.stderr.strip()[:200]})
            ledger_path.write_text(json.dumps(ledger, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
            print(f"VERIFY FAIL [{target_item['id']}]: Parity/Sanitizer failed -> REVERT IMMEDIATELY.")
            return 1

    # 2. Collect ABBA samples (either pre-measured lists or live interleaved execution)
    if args.samples_a and args.samples_b:
        a_samples = parse_float_list(args.samples_a)
        b_samples = parse_float_list(args.samples_b)
    elif args.cmd_a and args.cmd_b:
        rx = re.compile(args.metric_regex) if args.metric_regex else None
        a_samples, b_samples = [], []
        for _ in range(args.pairs):
            a_samples.append(run_metric_cmd(args.cmd_a, rx))
            b_samples.append(run_metric_cmd(args.cmd_b, rx))
            b_samples.append(run_metric_cmd(args.cmd_b, rx))
            a_samples.append(run_metric_cmd(args.cmd_a, rx))
    else:
        print("Error: provide either (--samples-a and --samples-b) or (--cmd-a and --cmd-b).", file=sys.stderr)
        return 1

    med_a = statistics.median(a_samples)
    med_b = statistics.median(b_samples)
    if med_a == 0:
        gain_pct = 0.0
    elif args.higher_is_better:
        gain_pct = 100.0 * (med_b - med_a) / abs(med_a)
    else:
        gain_pct = 100.0 * (med_a - med_b) / abs(med_a)

    if gain_pct >= args.min_gain_pct:
        decision = "KEEP"
        target_item["status"] = "KEPT"
        ledger["consecutive_noise_rejections"] = 0
    elif gain_pct < -abs(args.max_regression_pct):
        decision = "REVERT_REGRESSION"
        target_item["status"] = "REJECTED_REGRESSION"
        ledger["consecutive_noise_rejections"] = ledger.get("consecutive_noise_rejections", 0) + 1
    else:
        decision = "REVERT_NOISE"
        target_item["status"] = "REJECTED_NOISE"
        ledger["consecutive_noise_rejections"] = ledger.get("consecutive_noise_rejections", 0) + 1

    rec = {
        "decision": decision,
        "median_a": round(med_a, 4),
        "median_b": round(med_b, 4),
        "gain_pct": round(gain_pct, 3),
        "utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
    }
    target_item["measured_result"] = rec
    target_item["history"].append(rec)
    ledger_path.write_text(json.dumps(ledger, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")

    if args.json:
        print(json.dumps({"item_id": target_item["id"], **rec}, ensure_ascii=False, indent=2))
    else:
        action_msg = "Commit this lever and call `cuda_next.py next`." if decision == "KEEP" else "Revert working tree (`git checkout -- .`) and call `cuda_next.py next`."
        print(
            f"=== VERIFY [{target_item['id']}]: {decision} "
            f"(median A={rec['median_a']} -> B={rec['median_b']}, {gain_pct:+.2f}%) ===\n"
            f"Action: {action_msg}"
        )
    return 0


def cmd_status(args: argparse.Namespace) -> int:
    ledger = json.loads(Path(args.ledger).read_text(encoding="utf-8"))
    state, _ = pick_next_item(ledger)
    lines = [
        f"### CUDA Optimization Ledger (`{ledger['gpu']}`, `{ledger['sms']} SMs`, state: `{state}`)",
        "",
    ]
    if ledger.get("saturated_skipped"):
        lines.append("**Near-Roofline Saturated Kernels Auto-Skipped (`>= 85%` ceiling):**")
        for sk in ledger["saturated_skipped"]:
            lines.append(
                f"- `{sk['target']}`: `{sk['per_step_us']:.1f} us/step`, `eta = {100*sk['eta']:.1f}%` "
                f"(`DRAM={sk['dram_pct']:.1f}%`, `Compute={sk['compute_pct']:.1f}%`, remaining slack `{sk['remaining_slack_us']:.1f} us`)"
            )
        lines.append("")
    lines.extend([
        "| ID | Track / Gate | Tier | Category | Target | Est. Save (`us/step`) | Status | Measured ABBA |",
        "| :--- | :--- | :--- | :--- | :--- | ---: | :--- | :--- |",
    ])
    for it in ledger["items"]:
        mr = it.get("measured_result")
        if mr and "median_a" in mr:
            m_str = f"`{mr['median_a']} -> {mr['median_b']}` (`{mr['gain_pct']:+.2f}%`)"
        elif mr and "kld_delta" in mr:
            m_str = f"`ΔKLD={mr['kld_delta']} > {mr['max_kld_delta']}`"
        else:
            m_str = "—"
        pg = it.get("precision_gate") or {}
        g_lbl = "`0-ULP`" if it.get("track", "LOSSLESS_0ULP") == "LOSSLESS_0ULP" else f"`ΔKLD<={pg.get('max_kld_delta')} vs {str(pg.get('reference_precision','')).upper()}`"
        lines.append(
            f"| `{it['id']}` | {g_lbl} | `{it['tier']}` | `{it['category']}` | `{it['target']}` | "
            f"`{it['est_save_us_per_step']:.1f}` | **{it['status']}** | {m_str} |"
        )
    print("\n".join(lines))
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Deterministic CUDA Next-Action Prescriber & Hill-Climbing Ledger.")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_scan = sub.add_parser("scan", help="Join Nsys .sqlite + SASS dumps to generate prioritized optimization ledger")
    p_scan.add_argument("--sqlite", default=None, help="Path to Nsight Systems .sqlite export")
    p_scan.add_argument("--binary", default=None, help="Compiled CUDA binary/.cubin/.o for cuobjdump")
    p_scan.add_argument("--sass-file", default=None, help="Saved `cuobjdump -sass` text output")
    p_scan.add_argument("--res-file", default=None, help="Saved `cuobjdump -res-usage` text output")
    p_scan.add_argument("--ncu-csv", default=None, help="Optional `ncu --csv` output to skip >=85%% saturated kernels & rank strictly by Slack = Nsys_us * (1 - eta)")
    p_scan.add_argument("--saturation-pct", type=float, default=DEFAULT_SATURATION_PCT, help="Roofline saturation threshold %% to auto-skip (default 85.0)")
    p_scan.add_argument("--start-ns", type=int, default=None, help="Optional trace start timestamp (ns) for steady-state windowing")
    p_scan.add_argument("--end-ns", type=int, default=None, help="Optional trace end timestamp (ns) for steady-state windowing")
    p_scan.add_argument("--no-steady-state-auto", action="store_true", help="Disable automatic windowing to CUDA Graph replay span")
    p_scan.add_argument("--weights-dir", default=None, help="Checkpoint directory to auto-inspect master source precision (config.json / hf_quant_config.json / safetensors headers)")
    p_scan.add_argument("--source-precision", default=None, help="Master data precision override (e.g. 'bf16', 'nvfp4', or 'moe=nvfp4,ple=fp8,default=bf16')")
    p_scan.add_argument("--target-precision", default="nvfp4", help="Target precision for structural ceiling-shift proposals (default: nvfp4; e.g. nvfp4, fp8, int8)")
    p_scan.add_argument("--gpu", required=True, help="Target GPU preset (e.g. rtx_pro_4500, rtx_5070_ti, rtx_pro_5000, rtx_5090)")
    p_scan.add_argument("--steps", type=int, default=None, help="Decode/verify steps in trace for per-step us normalization")
    p_scan.add_argument("--plateau-limit", type=int, default=3, help="Stop after N consecutive noise/regression rejections")
    p_scan.add_argument("--ledger", default="opt_ledger.json", help="Output ledger JSON path")
    p_scan.add_argument("--json", action="store_true", help="Emit JSON output")

    p_next = sub.add_parser("next", help="Pop the #1 untried CUDA optimization task (or STOP_PLATEAU_REACHED)")
    p_next.add_argument("--ledger", default="opt_ledger.json", help="Ledger JSON path")
    p_next.add_argument("--allow-precision-shift", action="store_true", help="Also assign KLD-gated STRUCTURAL_PRECISION_SHIFT items (default assigns 0-ULP lossless items first)")
    p_next.add_argument("--json", action="store_true", help="Emit JSON output")

    p_ver = sub.add_parser("verify", help="Verify current lever via parity + ABBA and record KEEP or REVERT")
    p_ver.add_argument("--ledger", default="opt_ledger.json", help="Ledger JSON path")
    p_ver.add_argument("--item-id", default=None, help="Item ID (defaults to current IN_PROGRESS item)")
    p_ver.add_argument("--parity-cmd", default=None, help="0-ULP / sanitizer command that must exit 0")
    p_ver.add_argument("--kld-delta", type=float, default=None, help="Measured ΔKLD against original master source precision (required for STRUCTURAL_PRECISION_SHIFT)")
    p_ver.add_argument("--cmd-a", default=None, help="Baseline benchmark command A")
    p_ver.add_argument("--cmd-b", default=None, help="Candidate benchmark command B")
    p_ver.add_argument("--pairs", type=int, default=5, help="ABBA pairs when running --cmd-a/--cmd-b (default 5)")
    p_ver.add_argument("--metric-regex", default=None, help="Regex with 1 capture group for metric")
    p_ver.add_argument("--samples-a", default=None, help="Comma-separated pre-measured A samples (for remote GPU runs)")
    p_ver.add_argument("--samples-b", default=None, help="Comma-separated pre-measured B samples (for remote GPU runs)")
    p_ver.add_argument("--higher-is-better", action="store_true", help="Higher metric = better (e.g. tok/s)")
    p_ver.add_argument("--min-gain-pct", type=float, default=0.8, help="Minimum %% improvement to KEEP (default 0.8%%)")
    p_ver.add_argument("--max-regression-pct", type=float, default=0.5, help="Regression threshold %%")
    p_ver.add_argument("--json", action="store_true", help="Emit JSON output")

    p_st = sub.add_parser("status", help="Print PR-ready Markdown table of optimization ledger")
    p_st.add_argument("--ledger", default="opt_ledger.json", help="Ledger JSON path")

    args = parser.parse_args()
    if args.cmd == "scan":
        return cmd_scan(args)
    if args.cmd == "next":
        return cmd_next(args)
    if args.cmd == "verify":
        return cmd_verify(args)
    if args.cmd == "status":
        return cmd_status(args)
    return 1


if __name__ == "__main__":
    sys.exit(main())
