#!/usr/bin/env bash
set -euo pipefail
# Run after check_projection.sh and check_verified.sh.
abc=$(cd "${1:?give the prepared abc-lean directory}" && pwd)
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
base=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$abc/.lake/build/lib/lean:$base"
dest=.lake/build/lib/lean/Inputs
mkdir -p "$dest"
lean -DautoImplicit=false -o "$dest/Absolute.olean" Inputs/Absolute.lean
lean -DautoImplicit=false Tests/Absolute.lean
lean -DautoImplicit=false -o "$dest/Conditional.olean" Inputs/Conditional.lean
mkdir -p .lake/build/lib/lean/Tests
for t in Raw Search Formula Paper; do
  lean -DautoImplicit=false -o ".lake/build/lib/lean/Tests/$t.olean" "Tests/$t.lean"
done
lean -DautoImplicit=false -o .lake/build/lib/lean/Tests/Conditional.olean Tests/Conditional.lean
