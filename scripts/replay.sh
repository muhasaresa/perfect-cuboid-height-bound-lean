#!/usr/bin/env bash
set -euo pipefail
# Run from lean_height_bound after restoring the private Mathlib cache.
# The optional positional arguments are already prepared dependency directories.
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
mode=--standard-only
case "${1:-}" in
  --kernel) shift ;;
  --reference) mode=--reference; shift ;;
  --*) echo "usage: bash scripts/replay.sh [--kernel|--reference] [ABC_DIR [SATO_DIR]]" >&2; exit 2 ;;
esac
if [[ $# -gt 2 ]]; then echo "unexpected arguments" >&2; exit 2; fi
abc=${1:-.local/abc}
python3 scripts/check_pins.py
if [[ ! -d "$abc" ]]; then python3 scripts/prepare_inputs.py "$abc"; fi
python3 scripts/verify_sources.py abc "$abc"
if [[ $mode == --standard-only ]]; then
  sato=${2:-.local/kernel-sato}
  if [[ ! -d "$sato" ]]; then python3 scripts/prepare_sato.py --kernel "$sato"; fi
  python3 scripts/verify_sources.py kernel "$sato"
  python3 scripts/audit_port.py "$sato" --sources-only
else
  sato=${2:-.local/sato}
  if [[ ! -d "$sato" ]]; then python3 scripts/prepare_sato.py "$sato"; fi
  python3 scripts/verify_sources.py reference "$sato"
fi
bash scripts/check.sh
bash scripts/check_inputs.sh "$abc"
bash scripts/check_adapters.sh "$abc"
bash scripts/check_jacobian.sh "$abc"
bash scripts/check_verified.sh "$abc"
bash scripts/check_projection.sh "$abc"
bash scripts/check_curve.sh "$abc"
(cd "$sato" && lake --fail-fast build +CuboidCurves.PaperExceptional)
if [[ $mode == --standard-only ]]; then
  python3 scripts/audit_port.py "$sato"
  bash scripts/check_certificates.sh "$sato"
fi
bash scripts/check_comparison.sh "$abc" "$sato"
bash scripts/check_final.sh "$abc" "$sato" "$mode"
bash scripts/check_bodies.sh "$abc" "$sato" "$mode"
if [[ $mode == --standard-only ]]; then bash scripts/recheck.sh "$abc" "$sato"; fi
