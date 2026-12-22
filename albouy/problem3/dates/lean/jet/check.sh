#!/usr/bin/env bash
# Run under lake env in ordinary/lean, using the two verified builds.
set -euo pipefail
cd "$(dirname "$0")/.."
base=${1:?supply the absolute ordinary verification output directory}
dates=${2:?supply the absolute dates verification output directory}
test -s "$base/SampledFinal.olean"
test -s "$dates/FastOriginFinal.olean"
mkdir -p .work
dest=$(mktemp -d "$PWD/.work/jet.XXXXXXXX")
export LEAN_PATH="$dest:$dates:$base:${LEAN_PATH:?run under lake env}"
export LEAN_NUM_THREADS=1
for name in Circuit Rank Table Inverse Newton Sheet Image Physical Dates Count Audit; do
  lean -j1 -DwarningAsError=true -R jet -o "$dest/Jet$name.olean" "jet/Jet$name.lean"
done
leanchecker --fresh --verbose JetAudit
