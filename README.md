# Machine-Checked Exact Separation of Segmented Prefix Copies, Ordered Reads, Whole-Tensor Copies, and Rematerialization in Contiguous SRAM

Author: Zining Li (Independent Researcher)
Release: v1.0.0

This archive ships the pure-source verification suite for a synthetic `37N`-node single-sink diamond-chain graph family executing in a shared contiguous SRAM of total capacity `B` bytes (including a fixed `64`-byte input page at `[0, 64)`), allowing arbitrary integer byte addresses, unbounded rematerialization, multiple live versions, and cross-stage interleaving.

## Main Results

- **Exact three-way separation on `7488 <= B < 7744` (`delta = 7744 - B`)**:
  - Segmented prefix copy with two-slice logical gather (`Scatter.Feasible`): feasible iff `M >= N` and `T >= N(7744 - B)` (`splitExact`, `oneByteEach`). At `B = 7743` B, `N = 4` stages require `4` copies and `4` payload bytes (`examples/prefix_7743.json`).
  - Partial copy with ordered linear reads only (`Readable`): feasible iff `M >= N` and `T >= 1536N` (`noIdleGain`, `readGap`). Allowing fragmentation between reads yields zero payload savings.
  - Whole-tensor copy (`Whole`): feasible iff `M >= N` and `T >= 1536N` (`wholeExact`, `threeWay`). At `B = 7743` B, `N = 4` stages require `4` copies and `6144` payload bytes (`examples/whole_7743.json`).
  - Pure rematerialization (`Remat`): infeasible below `7744` B, feasible at `B >= 7744` (`pureExact`, `silent`).
- **Whole-copy Pareto frontier and 1-byte policy switch (`6784..6911` B)**:
  - Exact `N+1`-point non-dominated frontiers: `(4N + 2k, 5760N - 1152k)` on `6784..6847` B and `(4N + k, 5760N - 1216k)` on `6848..6911` B (`Compose.convolution`, `Scaling.exactBand`, `Skyline.skyline`).
  - Symbolic copy overhead `576 < p < 1216` switches the unique optimal budget pair from `(4N, 5760N)` to `(5N, 4544N)` at `6847 -> 6848` B (`Switch.oneByte`).
- **Dominating the mixed-band frontier (`6784..6911` B)**:
  - A single 4-copy-per-segment prefix-rotation schedule achieves `(4N, N(2304 - 3(B - 6784)))`, dominating all `N+1` whole-copy frontier points by at least `2304N` payload bytes (`Separation.mixedBreak`, `mixedSeparation`).

## Directory Layout

- `lean/` - `lean-toolchain` (`v4.36.0`), `lakefile.toml`, and `39` pure-`Init` Lean 4 modules (`Gap` 5, `Diamond` 12, `River` 8, `Scatter/Emit` 14). Zero `set_option` directives appear in any module.
- `data/` - Base stage-1 DAG (`stage1_graph.json`) and three template timing traces (`template_k4_trace.json`, `template_k1_trace.json`, `template_k0_trace.json`).
- `examples/` - `graph.json` (`148`-node 4-stage DAG) and `10` verified 4-stage physical traces (`mixed_{6784,6847,6848,6911}.json`, `prefix_{7488,7619,7743}.json`, `whole_{7488,7743}.json`, `static_7744.json`).
- `python/byte_machine.py` - Independent Python 3 stdlib physical byte-address machine replaying all `641` kernel-exported single-stage instances, `10` four-stage traces, and `10` destructive negative controls.
- `verify_all.py` - Single-entry cold verifier (generic hygiene check, cold Lean 4.36.0 build, `leanchecker -v` on all `39` modules, `201` `#print axioms` checks, `Emit.lean` data export, `3` Lean kernel negative controls, and physical byte-machine replay).
- `reproduce_all.sh` - Single-core POSIX wrapper around `verify_all.py`.
- `LICENSE` - MIT License.

No binaries, `.olean` files, or `.pyc` caches ship in this archive.

## Reproduction

Requires Python 3.10+ and Lean `v4.36.0` (`lean` and `leanchecker` on `PATH`).

```bash
./reproduce_all.sh
```

Isolated single-core invocation:

```bash
env -i PATH="<lean-4.36.0-bin>:/usr/bin:/bin" \
  MIMALLOC_ARENA_RESERVE=16384 \
  OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 \
  PYTHONDONTWRITEBYTECODE=1 \
  nice -n 10 taskset -c 0 python3 -IB verify_all.py
```

All Lean builds and exports run inside temporary directories so the archive stays clean. Peak resident memory stays below `1.0 GiB` with `lean -j1 -s16384 -M1024` and `LEAN_NUM_THREADS` unset.

## Lean 4.36.0 Inventory

- **39 modules**: `Gap`, `Gap.Unbounded`, `Gap.Batch`, `Gap.Network`, `Gap.Cut` (`41` theorems, `24` `#print axioms`); `Diamond`, `Projection`, `Accounting`, `Carry`, `Walls`, `Frontier`, `Plan`, `Tables`, `Serial`, `Exact`, `Absolute`, `Canary` (`89` theorems, `67` `#print axioms`); `River`, `Ports`, `Tiles`, `Stitch`, `Compose`, `Scaling`, `Skyline`, `Switch` (`70` theorems, `55` `#print axioms`); `Scatter`, `Residue`, `Obstruction`, `Affine`, `Rotate`, `Checks`, `Templates`, `Wire`, `Supply`, `Threshold`, `Capacity`, `Readback`, `Separation`, `Emit` (`90` theorems, `55` `#print axioms`).
- **Totals**: `290` theorem declarations, `201` audited public `#print axioms` checks (`146` inherited + `55` new in `Scatter.*`), `0` `set_option` directives, `0` forbidden tokens (`sorry`, `admit`, `axiom`, `sorryAx`, `native_decide`, `unsafe`, `opaque`, `partial`, `extern`, `implemented_by`, `run_tac`, `run_cmd`, `macro`, `elab`, `Mathlib`). All audited theorems depend only on subsets of `{propext, Classical.choice, Quot.sound}`.
- `Emit.lean` is an export-only runner; no proof module imports it.

## Scope Boundaries and Open Problems

- Results apply strictly to the synthetic `37N` single-sink diamond-chain family with symbolic byte payloads and move counts. They are not real-hardware latency measurements or speedup claims.
- Models omit scatter-gather descriptor overhead, DMA round-trip latency, bank conflicts, alignment padding, and off-chip spilling.
- **Open**: On `6784..6911` B, the residue-column payload lower bound and the 4-copy segmented witness still differ by `384N` bytes. The full Pareto-optimal table for segmented prefix copies on that band remains open.
