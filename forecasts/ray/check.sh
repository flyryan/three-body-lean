#!/usr/bin/env bash
# From the project root, after forecasts/verify.sh.
set -euo pipefail
run=${1:?supply the build directory printed by forecasts/verify.sh}
burrau=${BURRAU_PROOF:-.local/burrau-proof}
right=${RIGHT_PROOF:-.local/right-proof}
test -s "$run/lib/BravoAudit.olean"
test -s "$burrau/BurrauKernel.olean"
test -s "$right/RightTriangle.olean"
dest=$(mktemp -d "$PWD/.local/ray.XXXXXXXX")
export LEAN_PATH="$dest:$run/lib:$burrau:$right:${LEAN_PATH:?run under lake env}"
export LEAN_NUM_THREADS=1
for mod in Energy Phase Grid Cross Index Runs Release Result Audit; do
  lean -j1 -DwarningAsError=true -R forecasts/ray -o "$dest/Ray$mod.olean" \
    "forecasts/ray/Ray$mod.lean"
done
leanchecker --fresh --verbose RayAudit
