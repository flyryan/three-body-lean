#!/usr/bin/env bash
set -euo pipefail
base=${1:?supply the output directory of the escape package verification}
test -f "$base/CycleOutcomeCriterion.olean"
dest=$(mktemp -d "$PWD/.work/modes.XXXXXXXX")
export LEAN_PATH="$dest:$base:${LEAN_PATH:?run under lake env}"
for name in GapMatrix GapWindows GapEscape GapAudit; do
  lean -j1 -DwarningAsError=true -R modes -o "$dest/$name.olean" "modes/$name.lean"
done
leanchecker --fresh --verbose GapAudit
