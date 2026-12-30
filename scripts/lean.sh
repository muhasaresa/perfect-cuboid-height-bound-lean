#!/usr/bin/env bash
# Check a client's Lean file against the full composition after replay.
# From lean_height_bound, supply optional overrides when using custom paths.
set -euo pipefail
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
abc=${CUBOID_ABC:-.local/abc}
sato=${CUBOID_SATO:-.local/kernel-sato}
if [[ $# == 0 ]]; then
  echo "usage: bash scripts/lean.sh FILE.lean [additional Lean arguments]" >&2
  exit 2
fi
for f in .lake/build/lib/lean/Inputs/Main.olean \
  "$abc/.lake/build/lib/lean/Final/EffectiveMordell.olean" \
  "$sato/.lake/build/lib/lean/CuboidCurves/ArithmeticMain.olean"; do
  if [[ ! -f "$f" ]]; then
    echo "Missing $f. Complete bash scripts/replay.sh --kernel first." >&2
    exit 1
  fi
done
abc=$(cd "$abc" && pwd)
sato=$(cd "$sato" && pwd)
base=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$sato/.lake/build/lib/lean:$abc/.lake/build/lib/lean:$base"
exec lean -DautoImplicit=false "$@"
