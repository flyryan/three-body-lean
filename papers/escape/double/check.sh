#!/usr/bin/env bash
# Run under lake env, with absolute paths to the three verified outputs.
set -euo pipefail
cd "$(dirname "$0")/.."
base=${1:?supply the Escape verification output path}
dates=${2:?supply the Several Dates verification output path}
launch=${3:?supply the launch verification output path}
test -s "$base/CycleOutcomeCriterion.olean"
test -s "$dates/FastOriginFinal.olean"
test -s "$launch/OutwardAudit.olean"
mkdir -p .work
dest=$(mktemp -d "$PWD/.work/double.XXXXXXXX")
echo "New output at $dest"
export LEAN_PATH="$dest:$launch:$base:$dates:${LEAN_PATH:?run under lake env}"
export LEAN_NUM_THREADS=1
for name in Impulse Bands Sign Geometry Hermite Degree Residue Pair Flips \
    Lateral Polar Read Clock Project Rows Single Finite Adjoin Free Along Panel \
    Scale Code Product Dimension Shear Transfer Units Entry Orbit Local Cartesian Final Audit; do
  lean -j1 -DwarningAsError=true -R double -o "$dest/Double$name.olean" "double/Double$name.lean"
done
leanchecker --fresh --verbose DoubleAudit
