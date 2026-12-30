#!/usr/bin/env bash
set -euo pipefail
# Run after check_adapters.sh and the full abc-lean build.
abc=$(cd "${1:?give the prepared abc-lean directory}" && pwd)
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
base=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$abc/.lake/build/lib/lean:$base"
dest=.lake/build/lib/lean/Inputs
mkdir -p "$dest"
for m in Generic Generate Projection Genus Chosen Eliminant; do
  echo "Checking Inputs.$m"
  lean -DautoImplicit=false -o "$dest/$m.olean" "Inputs/$m.lean"
done
lean -DautoImplicit=false Tests/Projection.lean
