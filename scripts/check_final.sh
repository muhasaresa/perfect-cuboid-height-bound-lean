#!/usr/bin/env bash
set -euo pipefail
# Requires the common V/M, projection, curve and comparison checks.
abc=$(cd "${1:?give the prepared abc-lean directory}" && pwd)
sato=$(cd "${2:?give the prepared Sato directory}" && pwd)
mode=${3:---standard-only}
case "$mode" in
  --reference|--standard-only) ;;
  *) echo "Choose --reference or --standard-only" >&2; exit 2 ;;
esac
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
base=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$sato/.lake/build/lib/lean:$abc/.lake/build/lib/lean:$base"
dest=.lake/build/lib/lean/Inputs
mkdir -p "$dest"
for m in CurveField Image Pullback Sato Main Consequences; do
  echo "Checking Inputs.$m"
  lean -DautoImplicit=false -o "$dest/$m.olean" "Inputs/$m.lean"
done
lean -DautoImplicit=false Tests/Image.lean
tests=.lake/build/lib/lean/Tests
mkdir -p "$tests"
lean -DautoImplicit=false -o "$tests/GeometricOpen.olean" Tests/GeometricOpen.lean
lean -DautoImplicit=false -o "$tests/Standalone.olean" Tests/Standalone.lean
lean -DautoImplicit=false -o "$tests/Signed.olean" Tests/Signed.lean
lean -DautoImplicit=false -o "$tests/Arithmetic.olean" Tests/Arithmetic.lean
lean -DautoImplicit=false -o "$tests/Release.olean" Tests/Release.lean | tee .lake/build/release-audit.log
if ! lean -DautoImplicit=false Tests/Interfaces.lean > .lake/build/interfaces.log 2>&1; then
  cat .lake/build/interfaces.log >&2
  exit 1
fi
sha256sum --check Tests/Interfaces.sha256
python3 scripts/audit_release.py .lake/build/release-audit.log "$mode"
python3 scripts/test_audit.py .lake/build/release-audit.log "$mode"
lean -j1 --run scripts/routes.lean | tee .lake/build/routes.log
