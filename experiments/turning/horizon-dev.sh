#!/usr/bin/env bash
# Supply HORIZON_BASE as the LEAN_PATH including the 1811 predecessor modules and mathlib.
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c horizon.sha256 >/dev/null
export LEAN_NUM_THREADS=1
mkdir -p .work
case "${1:-build}" in
  build)
    fresh=$(mktemp -d "$PWD/.work/horizon.XXXXXXXX")
    mkdir "$fresh/LinePivot" "$fresh/LineEven" "$fresh/LineHinge" "$fresh/LineHorizon"
    export LEAN_PATH="$fresh:${HORIZON_BASE:?Set HORIZON_BASE as above}"
    while read -r m; do
        echo "Checking $m"
        lean -j1 -DwarningAsError=true -o "$fresh/$m.olean" "$m.lean"
    done <horizon.list
    lean -j1 -DwarningAsError=true -o "$fresh/HorizonAudit.olean" HorizonAudit.lean
    lean -j1 -DwarningAsError=true HorizonScan.lean >"$fresh/scan.log"
    tail -1 "$fresh/scan.log"
    printf '%s\n' "$fresh" >.work/horizon.latest
    ;;
  replay)
    fresh=$(cat .work/horizon.latest)
    export LEAN_PATH="$fresh:${HORIZON_BASE:?Set HORIZON_BASE as above}"
    leanchecker --fresh --verbose HorizonAudit >"$fresh/replay.log"
    echo "Fresh HorizonAudit replay passed."
    ;;
  *) echo "Expected build or replay" >&2; exit 2 ;;
esac
shasum -a 256 -c horizon.sha256 >/dev/null
echo "Extension inputs unchanged."
