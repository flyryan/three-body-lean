#!/usr/bin/env bash
# Run from albouy/Wintner with the preceding three proof directories in order.
set -euo pipefail
cd "$(dirname "$0")/../../../.."
proof=uneven/masses/spacing/profiles
: "${1:?First argument must be the output directory of uneven/verify.sh}"
: "${2:?Second argument must be the output directory of uneven/masses/verify.sh}"
: "${3:?Third argument must be the output directory of uneven/masses/spacing/verify.sh}"
base=$(cd "$1" && pwd)
masses=$(cd "$2" && pwd)
spacing=$(cd "$3" && pwd)
test -f "$base/UnevenAudit.olean"
test -f "$masses/PairedAudit.olean"
test -f "$spacing/BalanceAudit.olean"
check_sources() {
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum -c "$proof/Sources.sha256"
    else
        shasum -a 256 -c "$proof/Sources.sha256"
    fi
}
check_sources >/dev/null
export LEAN_NUM_THREADS=1
mode=${4:-all}
case "$mode" in
    all|build)
        mkdir -p build
        out=$(mktemp -d "$PWD/build/profiles.XXXXXXXX")
        ;;
    replay)
        : "${5:?For replay, give the output directory from build as argument five}"
        out=$(cd "$5" && pwd)
        test -f "$out/ZeroAudit.olean"
        ;;
    *) echo "Use all, build, or replay followed by an output directory." >&2; exit 2 ;;
esac
export LEAN_PATH="$out:$spacing:$masses:$base:${LEAN_PATH:?Run with lake env}"
if [[ "$mode" != replay ]]; then
    echo "Compiling the speed and offset results in $out"
    while IFS= read -r src; do
        file=${src#"$proof/"}
        mkdir -p "$out/${file%/*}"
        cp "$src" "$out/$file"
        echo "Checking $file"
        lean -j1 -DwarningAsError=true -R "$out" -o "$out/${file%.lean}.olean" "$out/$file"
    done < "$proof/proof.list"
    cp "$proof"/{ZeroAudit,ZeroScan}.lean "$out/"
    lean -j1 -DwarningAsError=true -R "$out" -o "$out/ZeroAudit.olean" "$out/ZeroAudit.lean"
    lean -j1 -DwarningAsError=true -R "$out" "$out/ZeroScan.lean"
    echo "Compilation and declaration scan passed."
fi
if [[ "$mode" != build ]]; then
    while IFS= read -r src; do
        cmp "$src" "$out/${src#"$proof/"}"
    done < "$proof/proof.list"
    cmp "$proof/ZeroAudit.lean" "$out/ZeroAudit.lean"
    cmp "$proof/ZeroScan.lean" "$out/ZeroScan.lean"
    leanchecker --verbose --fresh ZeroAudit
    echo "Fresh kernel replay passed."
fi
check_sources >/dev/null
echo "Input hashes verified."
echo "Output directory $out"
