#!/usr/bin/env bash
# Run from lean_height_bound after check_final.sh has built Tests.Release.
set -euo pipefail
abc=$(cd "${1:-.local/abc}" && pwd)
sato=$(cd "${2:-.local/kernel-sato}" && pwd)
mode=${3:---standard-only}
case "$mode" in
  --reference|--standard-only) ;;
  *) echo "Choose --reference or --standard-only" >&2; exit 2 ;;
esac
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1}
export LEAN_PATH="$sato/.lake/build/lib/lean:$abc/.lake/build/lib/lean:$(lake env printenv LEAN_PATH)"
mapfile -t targets < <(python3 -c 'import sys; sys.path.insert(0,"scripts"); import audit_release; print(*audit_release.REFERENCE, sep="\n")')
if [[ ${#targets[@]} != 56 ]]; then echo "missing audit roots" >&2; exit 1; fi
report=.lake/build/body-audit.log
lean -j1 --run scripts/body_audit.lean "${targets[@]}" | tee "$report" | grep -E '^(UNION|ROOT) '
python3 scripts/audit_release.py "$report" "$mode"
diff -u <(LC_ALL=C grep '^AUDIT ' .lake/build/release-audit.log | LC_ALL=C sort) \
        <(LC_ALL=C grep '^AUDIT ' "$report" | LC_ALL=C sort)
echo "Axioms from proof bodies match the individual Lean reports"
