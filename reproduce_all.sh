#!/bin/sh
set -eu
unset LEAN_NUM_THREADS
export MIMALLOC_ARENA_RESERVE=16384
export OMP_NUM_THREADS=1
export MKL_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1
SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$SCRIPT_DIR"
exec python3 -IB verify_all.py "$@"
