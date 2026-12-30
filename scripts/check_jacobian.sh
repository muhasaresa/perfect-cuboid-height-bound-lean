#!/usr/bin/env bash
set -euo pipefail
# Run from lean_height_bound after building the project and the abc-lean library.
abc=$(cd "${1:?give the prepared abc-lean directory}" && pwd)
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
base=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$abc/.lake/build/lib/lean:$base"
dest=.lake/build/lib/lean/Inputs
mkdir -p "$dest"
for m in Roots Motion Average JacobianBudget Direct; do
  echo "Checking Inputs.$m"
  lean -DautoImplicit=false -o "$dest/$m.olean" "Inputs/$m.lean"
done
lean -DautoImplicit=false Tests/Average.lean
