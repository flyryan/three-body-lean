#!/usr/bin/env bash
# From papers/escape, under lake env. See README.md for both input directories.
set -euo pipefail
cd "$(dirname "$0")/.."
base=${1:?supply the absolute Escape verification output path}
dates=${2:?supply the absolute Several Dates verification output path}
test -s "$base/CycleOutcomeCriterion.olean"
test -s "$dates/FastOriginFinal.olean"
mkdir -p .work
dest=$(mktemp -d "$PWD/.work/outward.XXXXXXXX")
mkdir "$dest/ThreeBody"
export LEAN_PATH="$dest:$base:$dates:${LEAN_PATH:?run under lake env}"
export LEAN_NUM_THREADS=1
for name in FlowTube UniformFlow LocalFlow ContinueTime; do
  lean -j1 -DwarningAsError=true -R ../.. -o "$dest/ThreeBody/$name.olean" "../../ThreeBody/$name.lean"
done
for name in Bounds Ray Limit Level Open Example Dates Audit; do
  lean -j1 -DwarningAsError=true -R launch -o "$dest/Outward$name.olean" "launch/Outward$name.lean"
done
leanchecker --fresh --verbose OutwardAudit
