#!/usr/bin/env bash
set -euo pipefail
# Requires check.sh, check_inputs.sh, check_adapters.sh, check_jacobian.sh in that order.
abc=$(cd "${1:?give the prepared abc-lean directory}" && pwd)
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
base=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$abc/.lake/build/lib/lean:$base"
dest=.lake/build/lib/lean/Inputs
mkdir -p "$dest"
lean -DautoImplicit=false -o "$dest/Verified.olean" Inputs/Verified.lean
lean -DautoImplicit=false Tests/Verified.lean
