#!/usr/bin/env bash
# Supply APEX_BASE as the LEAN_PATH including the 1811 predecessor modules and mathlib.
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c apex.sha256 >/dev/null
export LEAN_NUM_THREADS=1
mkdir -p .work
case "${1:-build}" in
  build)
    fresh=$(mktemp -d "$PWD/.work/apex.XXXXXXXX")
    mkdir "$fresh/LineApex"
    export LEAN_PATH="$fresh:${APEX_BASE:?Set APEX_BASE as above}"
    while read -r m; do
        echo "Checking $m"
        lean -j1 -DwarningAsError=true -o "$fresh/$m.olean" "$m.lean"
    done <apex.list
    lean -j1 -DwarningAsError=true -o "$fresh/ApexAudit.olean" ApexAudit.lean
    lean -j1 -DwarningAsError=true ApexScan.lean >"$fresh/scan.log"
    tail -1 "$fresh/scan.log"
    ( cd "$fresh"; find . -type f \( -name '*.olean*' -o -name '*.ir' \) -print | LC_ALL=C sort | while read -r f; do shasum -a 256 "$f"; done >objects.sha256 )
    printf '%s\n' "$fresh" >.work/apex.latest
    ;;
  replay)
    fresh=$(cat .work/apex.latest)
    export LEAN_PATH="$fresh:${APEX_BASE:?Set APEX_BASE as above}"
    (cd "$fresh"; shasum -a 256 -c objects.sha256 >/dev/null)
    leanchecker --fresh --verbose ApexAudit >"$fresh/replay.log"
    (cd "$fresh"; shasum -a 256 -c objects.sha256 >/dev/null)
    echo "Fresh ApexAudit replay passed."
    ;;
  *) echo "Expected build or replay" >&2; exit 2 ;;
esac
shasum -a 256 -c apex.sha256 >/dev/null
echo "Extension inputs unchanged."
