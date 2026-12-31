#!/usr/bin/env bash
# Fresh workspace. Every compiler and kernel replay is single-core and separately limited.
set -euo pipefail
export LEAN_NUM_THREADS=1 LEAN_STACK_SIZE_KB=16384 MIMALLOC_ARENA_RESERVE=32MiB
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT ELAN_TOOLCHAIN
lean --version
mkdir -p .lake/build/lib/lean/Gap
export LEAN_PATH="$PWD/.lake/build/lib/lean"
prior=(Diamond Projection Accounting Carry Walls Frontier Plan Tables Serial Exact Absolute Canary River Ports Tiles Stitch Compose Scaling Skyline Switch)
new=(Scatter Residue Obstruction Affine Rotate Checks Templates Wire Supply Threshold Capacity Readback Separation Emit)
for module in Gap Gap/Unbounded Gap/Batch Gap/Network Gap/Cut "${prior[@]}" "${new[@]}"; do
  echo "checking $module"
  prlimit --cpu=22 -- lean -j1 -s16384 -M640 -o "$LEAN_PATH/$module.olean" "$module.lean"
done
unset LEAN_PATH
for lib in Gap "${prior[@]}" "${new[@]}"; do
  echo "kernel $lib"
  prlimit --cpu=22 -- taskset -c 0 lake env leanchecker -v "$lib"
done
# Independent observation only. No proof imports Emit.
export LEAN_PATH="$PWD/.lake/build/lib/lean"
prlimit --cpu=22 -- lean -j1 -s16384 -M640 --run Emit.lean > instances.jsonl
