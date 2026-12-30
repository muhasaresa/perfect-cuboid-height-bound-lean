#!/usr/bin/env bash
set -euo pipefail
sato=$(cd "${1:?give the kernel-port directory}" && pwd)
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
export LEAN_PATH="$sato/.lake/build/lib/lean:$(lake env printenv LEAN_PATH)"
mkdir -p .lake/build
for t in Scalar Upper Groups Involutions Cusps Orbits Charts; do
  lean -DautoImplicit=false "Tests/Kernel$t.lean"
done | tee .lake/build/certificate-audit.log
python3 - <<'PY'
from pathlib import Path
import re

log = Path(".lake/build/certificate-audit.log").read_text()
rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
if len(rows) != 70 or len({name for name, _ in rows}) != 70:
    raise ValueError(f"expected 70 different reports, read {len(rows)}")
for name, axioms in rows:
    if {ax.strip() for ax in axioms.split(",")} - {"propext", "Quot.sound", "Classical.choice"}:
        raise ValueError(f"unexpected axiom for {name}: {axioms}")
print("Passed 70 kernel certificate axiom checks")
PY
