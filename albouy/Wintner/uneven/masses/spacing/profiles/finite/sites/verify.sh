#!/usr/bin/env bash
# Run from albouy/Wintner with the preceding five proof directories in order.
set -euo pipefail
cd "$(dirname "$0")/../../../../../.."
proof=uneven/masses/spacing/profiles/finite/sites
: "${1:?First argument must be the output directory of uneven/verify.sh}"
: "${2:?Second argument must be the output directory of uneven/masses/verify.sh}"
: "${3:?Third argument must be the output directory of uneven/masses/spacing/verify.sh}"
: "${4:?Fourth argument must be the output directory of uneven/masses/spacing/profiles/verify.sh}"
: "${5:?Fifth argument must be the output directory of uneven/masses/spacing/profiles/finite/verify.sh}"
base=$(cd "$1" && pwd)
masses=$(cd "$2" && pwd)
spacing=$(cd "$3" && pwd)
profiles=$(cd "$4" && pwd)
finite=$(cd "$5" && pwd)
test -f "$base/UnevenAudit.olean"
test -f "$masses/PairedAudit.olean"
test -f "$spacing/BalanceAudit.olean"
test -f "$profiles/ZeroAudit.olean"
test -f "$finite/FibreAudit.olean"
check_sources() {
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum -c "$proof/Sources.sha256"
    else
        shasum -a 256 -c "$proof/Sources.sha256"
    fi
}
check_sources >/dev/null
export LEAN_NUM_THREADS=1
mode=${6:-all}
case "$mode" in
    all|build)
        mkdir -p build
        out=$(mktemp -d "$PWD/build/sites.XXXXXXXX")
        ;;
    replay)
        : "${7:?For replay, give the output directory from build as argument seven}"
        out=$(cd "$7" && pwd)
        test -f "$out/ClusterAudit.olean"
        ;;
    *) echo "Use all, build, or replay followed by an output directory." >&2; exit 2 ;;
esac
export LEAN_PATH="$out:$finite:$profiles:$spacing:$masses:$base:${LEAN_PATH:?Run with lake env}"
if [[ "$mode" != replay ]]; then
    echo "Compiling the limiting velocity results in $out"
    while IFS= read -r src; do
        file=${src#"$proof/"}
        mkdir -p "$out/${file%/*}"
        cp "$src" "$out/$file"
        echo "Checking $file"
        lean -j1 -DwarningAsError=true -R "$out" -o "$out/${file%.lean}.olean" "$out/$file"
    done < "$proof/proof.list"
    cp "$proof"/{ClusterAudit,ClusterScan}.lean "$out/"
    lean -j1 -DwarningAsError=true -R "$out" -o "$out/ClusterAudit.olean" "$out/ClusterAudit.lean"
    lean -j1 -DwarningAsError=true -R "$out" "$out/ClusterScan.lean"
    echo "Compilation and declaration scan passed."
fi
if [[ "$mode" != build ]]; then
    while IFS= read -r src; do
        cmp "$src" "$out/${src#"$proof/"}"
    done < "$proof/proof.list"
    cmp "$proof/ClusterAudit.lean" "$out/ClusterAudit.lean"
    cmp "$proof/ClusterScan.lean" "$out/ClusterScan.lean"
    leanchecker --verbose --fresh ClusterAudit
    echo "Fresh kernel replay passed."
fi
check_sources >/dev/null
echo "Input hashes verified."
echo "Output directory $out"
