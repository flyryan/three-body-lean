#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"

case "${1:-}" in
  --offline) ;;
  "")
    imports=()
    while IFS= read -r mod; do
      imports+=("$mod")
    done < <(sed -n 's/^public import \(Mathlib[.][A-Za-z0-9_.]*\)$/\1/p' ThreeBody/*.lean | sort -u)
    lake exe cache get "${imports[@]}"
    ;;
  *) echo 'Usage: ./verify.sh [--offline]' >&2; exit 2 ;;
esac

lake build ThreeBody
audit="$(lake env lean Audit.lean)"
printf '%s\n' "$audit"
expected="$(grep -c '^#print axioms ' Audit.lean)"
found="$(printf '%s\n' "$audit" | grep -cF 'depends on axioms: [propext, Classical.choice, Quot.sound]' || true)"
if [ "$found" -ne "$expected" ] || [ "$expected" -eq 0 ]; then
  echo 'Unexpected axiom report. Inspect Audit.lean and the output above.' >&2
  exit 1
fi
# One process per proof module avoids a multi-module crash seen on macOS.
# ThreeBody.lean just imports the library and declares no constants.
LEAN_NUM_THREADS=1 lake env bash -euo pipefail -c '
  for source in ThreeBody/*.lean; do
    file="${source##*/}"
    leanchecker --verbose "ThreeBody.${file%.lean}"
  done
'
printf 'Kernel replay completed. All %s axiom reports matched.\n' "$expected"
