#!/usr/bin/env bash
set -euo pipefail
abc=$(cd "${1:-.local/abc}" && pwd)
sato=$(cd "${2:-.local/kernel-sato}" && pwd)
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1}
export LEAN_PATH="$sato/.lake/build/lib/lean:$abc/.lake/build/lib/lean:$(lake env printenv LEAN_PATH)"
mapfile -t targets < <(python3 -c 'import sys; sys.path.insert(0,"scripts"); import audit_release; print(*audit_release.REFERENCE, sep="\n")')
if [[ ${#targets[@]} != 56 ]]; then echo "missing replay roots" >&2; exit 1; fi
lean -j1 --run scripts/recheck.lean Tests.Release "${targets[@]}" | tee .lake/build/empty-kernel.log
