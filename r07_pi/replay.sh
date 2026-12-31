#!/usr/bin/env bash
# Offline audit from the project root. No solving or downloads.
set -euo pipefail
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$HOME/.local/bin:$PATH"
exec env OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 \
  LEAN_NUM_THREADS=1 LEAN_STACK_SIZE_KB=16384 MALLOC_ARENA_MAX=1 MIMALLOC_ARENA_RESERVE=32MiB \
  nice -n 10 prlimit --as=3221225472 --core=0 -- taskset -c "${REPLAY_CPU:-22}" \
  python3 -I -B -u r07_pi/lead_audit/replay.py
