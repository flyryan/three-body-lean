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
# Pin the name and exact axiom set for every declaration.
expected="$(grep -c '^#print axioms ' Audit.lean)"
test "$expected" -gt 0
reports="$(awk '/^#print axioms / {
  deps = $3 == "Seven.Cube.separation" ? "propext" : "propext, Classical.choice, Quot.sound"
  printf "%cThreeBody.%s%c depends on axioms: [%s]\n", 39, $3, 39, deps
}' Audit.lean)"
if [ "$audit" != "$reports" ]; then
  echo 'Unexpected axiom report. Inspect Audit.lean and the output above.' >&2
  exit 1
fi

# The public proof index lists each audited declaration once.
names="$(awk '/^#print axioms / { print $3 }' Audit.lean | LC_ALL=C sort)"
listed="$(awk -F '`' '/^## Complete axiom audit$/ { show = 1 }
  show && /^\* \[/ { print $2 }' docs/ProofIndex.md | LC_ALL=C sort)"
if [ "$names" != "$listed" ] || [ -n "$(printf '%s\n' "$names" | uniq -d)" ]; then
  echo 'The list in docs/ProofIndex.md must match Audit.lean exactly.' >&2
  exit 1
fi
printf 'All %s named axiom reports and proof index entries matched.\n' "$expected"
# One process per proof module avoids a multi-module crash seen on macOS.
# ThreeBody.lean just imports the library and declares no constants.
LEAN_NUM_THREADS=1 lake env bash -euo pipefail -c '
  for source in ThreeBody/*.lean; do
    file="${source##*/}"
    leanchecker --verbose "ThreeBody.${file%.lean}"
  done
'
printf 'Kernel replay completed. All %s axiom reports matched.\n' "$expected"
