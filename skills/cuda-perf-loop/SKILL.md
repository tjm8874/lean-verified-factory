---
name: cuda-perf-loop
description: >-
  Deterministic CUDA performance hill-climbing state machine (`cuda_next.py`).
  Joins Nsight Systems (.sqlite) traces with `cuobjdump` SASS/resource dumps to
  prescribe the single highest-gain next CUDA optimization (64 KiB SMEM cliff,
  GeForce 0.5x plain MMA, micro-kernel fusion pairs, repeated memcpy/memset,
  wave quantization, spills) and tracks KEEP/REVERT ABBA trials in a ledger.
---

# Deterministic CUDA Next-Action Loop (`cuda_next.py`)

Do not eyeball Nsys tables or guess which CUDA lever to try next. Run `cuda_next.py` so the state machine ranks bottlenecks by estimated saved `us/step`, hands you **one** lever at a time, records ABBA verdicts, and stops automatically on plateau.

Script path: `"$HOME/.gemini/config/plugins/lean-verified-factory/scripts/cuda_next.py"`

## 4-Step Closed Loop

### 1. Scan Nsys SQLite + Binary/SASS Once
Capture an Nsys node-level trace (`--cuda-graph-trace=node` -> `nsys export --type sqlite`) and scan alongside your compiled binary/cubin (or saved `cuobjdump -res-usage` / `-sass` files):
```bash
CUDA_NEXT="$HOME/.gemini/config/plugins/lean-verified-factory/scripts/cuda_next.py"
python3 "$CUDA_NEXT" scan \
  --sqlite trace_node.sqlite \
  --binary target/release/kernels.cubin \
  --ncu-csv ncu_roofline.csv \
  --weights-dir /path/to/checkpoint \
  --target-precision nvfp4 \
  --gpu rtx_pro_4500 \
  --steps 128 \
  --ledger opt_ledger.json
```
*(In addition to intra-kernel inefficiency `Slack = Nsys_us * (1 - eta)`, `v0.5.0` computes **structural & data-representation ceiling shifts** even on `>= 85%` saturated kernels: whole-loop CUDA Graph capture & fragmented sub-graph consolidation gaps, standalone quant/dequant/pack pass elimination, and `FP16/BF16/INT8/FP8 <-> NVFP4` precision shifts. Passing `--weights-dir` or `--source-precision` inspects the original checkpoint headers/`modules_to_not_convert` to anchor every precision gate strictly to the original master data precision — e.g. `0-ULP` when source is already `NVFP4`, tight scale-compose KLD for `NVFP4 -> FP8`, double-quant warnings for `FP8 -> NVFP4`, and 2.5x stricter KLD on protected `BF16` modules. Use `next --allow-precision-shift` and `verify --kld-delta <val>` for precision-shift items.)*

### 2. Request Your Single Next Assignment
```bash
python3 "$CUDA_NEXT" next --ledger opt_ledger.json
```
- Returns **1 action** (`P0_BLOCKER` -> `P1_HIGH` -> `P2_MEDIUM`, sorted by `est_save_us_per_step`), with exact kernel/pair names and byte deltas:
  - Auto-detects **`P0_BLOCKER: HOST_PINNED_PCIE_SPILL_OUTLIER`** when per-layer launches exhibit bimodal PCIe/UVA spill spikes (`>= 4x` resident `p25`).
  - Auto-windows `MEMCPY`/`MEMSET`/`OUTSIDE_CUDA_GRAPH` to the steady-state CUDA Graph replay span (ignoring one-time model load `HtoD` & zero-init `memset`; override via `--start-ns`/`--end-ns` or `--no-steady-state-auto`).
  - Filters out micro-kernel edges that already use Blackwell PDL (`GRIDDEPCONTROL` in SASS) and demotes low-L1-sensitivity weight-streaming SIMT `GEMV`s below L1-sensitive TC `GEMM`/Attention on the `sm_120` `64 KiB` SMEM cliff.
- Change **only that single lever**. If `next` outputs `STOP_PLATEAU_REACHED` or `STOP_ALL_ITEMS_EXHAUSTED`, stop editing kernels.

### 3. Verify With `0-ULP` Parity + Interleaved ABBA
```bash
# Local GPU execution:
python3 "$CUDA_NEXT" verify --ledger opt_ledger.json \
  --parity-cmd "./check_0ulp_and_memcheck.sh" \
  --cmd-a "./bench_base" --cmd-b "./bench_cand" \
  --metric-regex "([0-9.]+) tok/s" --higher-is-better --pairs 5

# Or pass pre-collected interleaved ABBA samples from a remote GPU node:
python3 "$CUDA_NEXT" verify --ledger opt_ledger.json \
  --samples-a "275.4,275.8,275.2,275.6,275.5" \
  --samples-b "283.9,284.4,284.1,283.8,284.2" \
  --higher-is-better
```
- **`KEEP`**: Commit the lever and run `next` again.
- **`REVERT_NOISE` / `REVERT_REGRESSION`**: Revert working tree (`git checkout -- .`); the ledger remembers the rejected item so it is never retried after context compaction.

### 4. Export Markdown Receipt for PR / Benchmark Docs
```bash
python3 "$CUDA_NEXT" status --ledger opt_ledger.json
```
