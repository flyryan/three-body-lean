#!/usr/bin/env bash
# Run after uneven/verify.sh with its final output directory as argument.
set -euo pipefail
cd "$(dirname "$0")/.."
: "${1:?Provide the output directory printed by uneven/verify.sh}"
base=$(cd "$1" && pwd)
test -f "$base/UnevenAudit.olean"
check_sources() {
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum -c uneven/Extension.sha256
    else
        shasum -a 256 -c uneven/Extension.sha256
    fi
}
check_sources >/dev/null
export LEAN_NUM_THREADS=1
mkdir -p build
out=$(mktemp -d "$PWD/build/refine.XXXXXXXX")
echo "Checking the calculator in $out"
export LEAN_PATH="$out:$base:${LEAN_PATH:?Run with lake env}"
while IFS= read -r src; do
    file=${src#*/}
    mkdir -p "$out/${file%/*}"
    cp "$src" "$out/$file"
    echo "Checking $file"
    lean -j1 -DwarningAsError=true -R "$out" -o "$out/${file%.lean}.olean" "$out/$file"
done < uneven/extension.list
cp uneven/{RefineAudit,RefineScan}.lean "$out/"
lean -j1 -DwarningAsError=true -R "$out" -o "$out/RefineAudit.olean" "$out/RefineAudit.lean"
lean -j1 -DwarningAsError=true -R "$out" "$out/RefineScan.lean"
lean -j1 -DwarningAsError=true uneven/LineRun.lean
leanchecker --verbose --fresh RefineAudit
check_sources >/dev/null
echo "Calculator compilation, axiom scan and kernel replay passed."
echo "Output directory $out"
