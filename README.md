# Exact 3-Way Rematerialization & Segmented-Read Separation on 37N Diamond Chains (Lean 4.36.0)

**Author:** Zining Li (`Independent Researcher`, GitHub: `@kingsgold`)  
**Target Repository:** <https://github.com/kingsgold/sram-remat-37n-separation-lean4>  
**Release:** `v1.0.0` (`2026-12-31`)  
**License:** MIT (code) / CC-BY-4.0 (documentation and certificates)  

## Summary of Verified Results

Exact dual-budget characterization (`r07_pi`, `Separation.lean`, `Threshold.lean`) on a `37N`-node single-sink diamond chain with shared SRAM capacity `B` (including 64-byte input), allowing arbitrary byte addresses, unlimited recomputation, multi-versioning, and cross-segment interleaving:
- For `B in [7488, 7743]`, partial copy with segmented logical reads needs `N` moves and **`N*(7744 - B)` bytes** (at `B=7743`: **1 byte/segment**), whereas contiguous-read partial copy and whole-block copy both need **`1536N` bytes**, and pure recomputation is **infeasible** (exact threshold `7744`).

## Honest Scope & Open Boundaries

Proven for the synthetic 37N diamond-chain family only (not a hardware wall-clock speedup claim); 384N byte gap remains between upper/lower bounds in the segmented model at 6784-6911 B.

## Hygiene & Cold-Audit Record

- Packaged clean source/certificate files: `34` (539,816 bytes uncompressed; `14` `.lean` files scanned).
- Privacy/internal-path hits: `0` | Compiled binary hits: `0` | Forbidden Lean token hits (`sorry`/`admit`/`native_decide`/`axiom`): `0`.
- Local standalone check on staged bundle: `SYNTAX_AND_JSON_PASS` (`py_checked=3 err=0, json_checked=12 err=0; upstream cold audit receipts all_passed=True.`).
- Lean 4.36.0 / 4.37.1 proofs were previously cold-checked with `lean --trust=0` / `leanchecker -v` in isolated single-core verification runs.

## Reproduction

Inspect the per-round subdirectories included here and run their included verification scripts (Python 3 / C++17 / Lean 4.36.0+ as applicable). No proprietary datasets, internal paths, pre-built binaries, or external API keys are required.
