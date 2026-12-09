# Credits & Technical Attribution

All code and prompts in `lean-verified-factory` are authored clean-room under the MIT License. We gratefully acknowledge the following public engineering insights and empirical benchmarks that informed its design:

- **Lauren Tan ("Poteto")** — 7-layer deterministic software engineering model (shifting agent judgment into type systems, static analysis, differential testing, formal verification, runtime invariants, and fast CI feedback loops while evaluating minimal agent skills/rules).
- **[LeanSonic](https://github.com/tjm8874/LeanSonic)** — Production validation of the 5 Machine Gates, Lean 4 whole-workspace axiom auditing, immutable-core protection, interleaved ABBA statistical benchmarking, independent Surprise QA, and transcript-based agent efficiency auditing (`v0.1.0` → `v2.19.0`).
- **HeavenOSK & dasungta_zhang** — Public A/B benchmarks on hybrid batched code reading and editing ([Gist `a398efb147a8fcc5efa07e74d6fbb254`](https://gist.github.com/HeavenOSK/a398efb147a8fcc5efa07e74d6fbb254)), extended here clean-room into the deterministic, line-numbered, all-or-nothing transactional `scripts/batch_io.py` CLI and `batched-code-io` skill.
- **`google/anneal`** (Apache-2.0), **`Aeneas`** (Apache-2.0), & **`kitproj/go2lean`** (MIT) — Formal verification hardening architecture (environment-level `collectAxioms`, independent kernel re-checking via `leanchecker`/`con-ron`, theorem proposition locking, `proven`/`assumed`/`unproven` receipts, guard mutation testing, and Rust/Go-to-Lean refinement bridges).
