#!/usr/bin/env bash
# Run this from lean_height_bound after bash scripts/replay.sh --kernel, on Linux.
set -euo pipefail
ulimit -c 0
if [[ $# -gt 1 || (${1:-} != "" && ${1:-} != --controls) ]]; then
  echo 'Usage: bash verification/run.sh [--controls]' >&2
  exit 2
fi
tools=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
abc=${CUBOID_ABC:-"$PWD/.local/abc"}
sato=${CUBOID_SATO:-"$PWD/.local/kernel-sato"}
export LEAN_NUM_THREADS=1 RAYON_NUM_THREADS=1
prefix=$(lean --print-prefix)
export PATH="$prefix/bin:$PATH"
base=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$sato/.lake/build/lib/lean:$abc/.lake/build/lib/lean:$base"
mapfile -t roots < <(python3 -c 'import sys; sys.path.insert(0,"scripts"); import audit_release; print(*audit_release.REFERENCE,sep="\n")')
test ${#roots[@]} -eq 56
out=$(mktemp -d .lake/build/external-XXXXXXXX)
echo "Reports in $out"
sha256sum "$prefix/bin/"{leanexport,nanoda_bin,lean4lean} | tee "$out/programs.log"
leanexport Tests.Release -- CuboidHeight.Test.arithmetic_count |
  python3 "$tools/controls.py" | tee "$out/controls.log"
if [[ ${1:-} == --controls ]]; then exit 0; fi
lean -j1 -DautoImplicit=false --run "$tools/Visit.lean" "$out/names.jsonl" "${roots[@]}" |
  tee "$out/visit.log"
grep -Fxq 'Agreed on 158873 declarations, 125466 theorems, 5725202 direct references' "$out/visit.log"
leanexport Tests.Release -- "${roots[@]}" | zstd -q -T1 -2 -o "$out/all.zst"
zstd -qdc "$out/all.zst" |
  python3 "$tools/inventory.py" "$out/names.jsonl" "${roots[@]}" | tee "$out/inventory.log"
grep -Fxq 'Direct names 158873 additional recursors 1758' "$out/inventory.log"
adds=$(awk '/^Inductive blocks / {print $NF}' "$out/inventory.log")
test -n "$adds"
zstd -qdc "$out/all.zst" | nanoda_bin "$tools/nanoda.json" | tee "$out/nanoda.log"
grep -Fxq 'Checked 160631 declarations with no errors' "$out/nanoda.log"
zstd -qdc "$out/all.zst" | lean4lean --import /dev/stdin | tee "$out/lean4lean.log"
grep -Fxq "checked $adds declarations" "$out/lean4lean.log"
echo "External checks passed"
