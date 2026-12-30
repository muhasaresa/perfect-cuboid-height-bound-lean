#!/usr/bin/env bash
# Compare two builds of one library on the pinned Lean toolchain.
set -euo pipefail
if [[ $# != 2 ]]; then echo 'Usage: bash verification/compare.sh DIR1 DIR2' >&2; exit 2; fi
tools=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
a="$1/.lake/build/lib/lean"
b="$2/.lake/build/lib/lean"
test -d "$a" && test -d "$b" || { echo 'Missing build directory' >&2; exit 1; }
export LEAN_NUM_THREADS=1 LC_ALL=C
mapfile -t mods < <(cd "$a" && find . -name '*.olean' -printf '%P\n' | sort)
test ${#mods[@]} -gt 0
diff <(printf '%s\n' "${mods[@]}") <(cd "$b" && find . -name '*.olean' -printf '%P\n' | sort)
lean -j1 -DautoImplicit=false --run "$tools/Compare.lean" "$a" "$b" "${mods[@]}"
python3 "$tools/objects.py" "$1" "$2"
