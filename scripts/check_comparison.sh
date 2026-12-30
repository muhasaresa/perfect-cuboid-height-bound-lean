#!/usr/bin/env bash
set -euo pipefail
# Run after the common V/M and projection builds.
abc=$(cd "${1:?give the prepared abc-lean directory}" && pwd)
sato=$(cd "${2:?give the prepared Sato directory}" && pwd)
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
base=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$sato/.lake/build/lib/lean:$abc/.lake/build/lib/lean:$base"
dest=.lake/build/lib/lean/Inputs
mkdir -p "$dest"
for m in Compare Complex; do
  lean -DautoImplicit=false -o "$dest/$m.olean" "Inputs/$m.lean"
done
lean -DautoImplicit=false Tests/Comparison.lean
