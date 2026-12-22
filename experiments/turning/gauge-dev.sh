#!/usr/bin/env bash
# Supply GAUGE_BASE as the LEAN_PATH including the 1824 predecessor modules and mathlib.
set -euo pipefail
cd "$(dirname "$0")"
shasum -a 256 -c gauge.sha256 >/dev/null
export LEAN_NUM_THREADS=1
mkdir -p .work
case "${1:-build}" in
  build)
    fresh=$(mktemp -d "$PWD/.work/gauge.XXXXXXXX")
    mkdir "$fresh/LineGauge"
    export LEAN_PATH="$fresh:${GAUGE_BASE:?Set GAUGE_BASE as above}"
    while read -r m; do
        echo "Checking $m"
        lean -j1 -DwarningAsError=true -o "$fresh/$m.olean" "$m.lean"
    done <gauge.list
    lean -j1 -DwarningAsError=true -o "$fresh/GaugeAudit.olean" GaugeAudit.lean
    lean -j1 -DwarningAsError=true GaugeScan.lean >"$fresh/scan.log"
    tail -1 "$fresh/scan.log"
    ( cd "$fresh"; find . -type f \( -name '*.olean*' -o -name '*.ir' -o -name '*.ir.sig' \) -print | LC_ALL=C sort | while read -r f; do shasum -a 256 "$f"; done >objects.sha256 )
    printf '%s\n' "$fresh" >.work/gauge.latest
    ;;
  replay)
    fresh=$(cat .work/gauge.latest)
    export LEAN_PATH="$fresh:${GAUGE_BASE:?Set GAUGE_BASE as above}"
    (cd "$fresh"; shasum -a 256 -c objects.sha256 >/dev/null)
    leanchecker --fresh --verbose GaugeAudit >"$fresh/replay.log"
    (cd "$fresh"; shasum -a 256 -c objects.sha256 >/dev/null)
    echo "Fresh GaugeAudit replay passed."
    ;;
  *) echo "Expected build or replay" >&2; exit 2 ;;
esac
shasum -a 256 -c gauge.sha256 >/dev/null
echo "Extension inputs unchanged."
