#!/usr/bin/env bash
set -euo pipefail
for name in "$@"; do
  python3 -I -B r07_pi/dev.py "$name"
done
