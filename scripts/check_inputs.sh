#!/usr/bin/env bash
set -euo pipefail
project=$PWD
cd "${1:?give the prepared abc-lean directory}"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
lake --fail-fast build +Statements.VojtaConjecture +Statements.EffectiveMordell +Statements.MordellPlaneCurves
lake env lean "$project/Tests/Statements.lean"
if [[ "${2:-}" == "--statements-only" ]]; then exit 0; fi
lake --fail-fast build +Final.VojtaConjecture +Final.EffectiveMordell +Final.MordellPlaneCurves
lake env lean "$project/Tests/Inputs.lean"
