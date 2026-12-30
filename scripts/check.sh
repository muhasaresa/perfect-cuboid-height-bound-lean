#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
lake build
for t in Raw Numerics Heights Search Body Charts Jacobian Cover Fibres Eliminate Factors Critical; do
  lake env lean "Tests/$t.lean"
done
lake env python3 scripts/test_mutations.py
