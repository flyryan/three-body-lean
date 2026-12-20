#!/usr/bin/env bash
# Use the two output directories in order, first uneven and then masses.
set -euo pipefail
cd "$(dirname "$0")/../../.."
: "${1:?Provide the output directory printed by uneven/verify.sh}"
base=$(cd "$1" && pwd)
test -f "$base/UnevenAudit.olean"
: "${2:?Provide the output directory printed by uneven/masses/verify.sh}"
masses=$(cd "$2" && pwd)
test -f "$masses/PairedAudit.olean"
check_sources() {
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum -c uneven/masses/spacing/Sources.sha256
    else
        shasum -a 256 -c uneven/masses/spacing/Sources.sha256
    fi
}
check_sources >/dev/null
export LEAN_NUM_THREADS=1
mkdir -p build
out=$(mktemp -d "$PWD/build/spacing.XXXXXXXX")
echo "Checking the spacing theorems in $out"
export LEAN_PATH="$out:$masses:$base:${LEAN_PATH:?Run with lake env}"
while IFS= read -r src; do
    file=${src#uneven/masses/spacing/}
    mkdir -p "$out/${file%/*}"
    cp "$src" "$out/$file"
    echo "Checking $file"
    lean -j1 -DwarningAsError=true -R "$out" -o "$out/${file%.lean}.olean" "$out/$file"
done < uneven/masses/spacing/proof.list
cp uneven/masses/spacing/{BalanceAudit,BalanceScan}.lean "$out/"
lean -j1 -DwarningAsError=true -R "$out" -o "$out/BalanceAudit.olean" "$out/BalanceAudit.lean"
lean -j1 -DwarningAsError=true -R "$out" "$out/BalanceScan.lean"
leanchecker --verbose --fresh BalanceAudit
check_sources >/dev/null
echo "Spacing compilation, axiom scan and kernel replay passed."
echo "Output directory $out"
