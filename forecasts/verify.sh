#!/usr/bin/env bash
# From the project root, after building both trajectory proofs, run
# lake env bash forecasts/verify.sh
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd -P)
project=$(pwd -P)
if [[ ! -f "$project/BurrauKernel.lean" || ! -f "$project/RightTriangle.lean" ]]; then
    echo 'Run from the project root with lake env bash forecasts/verify.sh' >&2
    exit 2
fi
: "${LEAN_PATH:?Please run inside lake env}"
burrau=${BURRAU_PROOF:-.local/burrau-proof}
right=${RIGHT_PROOF:-.local/right-proof}
if [[ ! -f "$burrau/BurrauKernel.olean" || ! -f "$right/RightTriangle.olean" ]]; then
    echo 'Build both trajectory proofs first. See forecasts/README.md.' >&2
    exit 2
fi
burrau=$(cd "$burrau" && pwd -P)
right=$(cd "$right" && pwd -P)
cmp "$project/BurrauKernel.lean" "$burrau/BurrauKernel.lean"
cmp "$project/RightTriangle.lean" "$right/RightTriangle.lean"
export LEAN_NUM_THREADS=1
if command -v sha256sum >/dev/null 2>&1; then
    sha=(sha256sum)
else
    sha=(shasum -a 256)
fi
# Keep the package search path valid in the isolated build directory.
paths=$(python3 -IB -c 'import os; print(os.pathsep.join(os.path.abspath(x) for x in os.environ["LEAN_PATH"].split(os.pathsep) if x))')
check_sources() {
    (cd "$src"; "${sha[@]}" -c Sources.sha256 >/dev/null)
}
check_sources
case "${1:-all}" in
    all|build)
        mkdir -p "$project/.local"
        run=$(mktemp -d "$project/.local/forecast.XXXXXXXX")
        echo "New build .local/${run##*/}"
        cp -R "$src"/{Bravo,Drive,Ephem} "$src"/*.lean "$src"/*.list "$src"/ephem_tile.py "$run/"
        cd "$run"
        mkdir -p lib/Bravo lib/Drive lib/Ephem
        python3 -IB ephem_tile.py "$burrau"
        ;;
    replay)
        run=${2:?supply the build directory printed by the build step}
        cd "$run"
        run=$(pwd -P)
        test -f lib/BravoAudit.olean
        ;;
    *)
        echo 'Usage: lake env bash forecasts/verify.sh [all|build|replay BUILD_DIR]' >&2
        exit 2
        ;;
esac
compare_inputs() {
    for f in Bravo/*.lean Drive/*.lean Ephem/*.lean *.lean *.list ephem_tile.py; do
        cmp "$f" "$src/$f"
    done
    for t in .ephem/BurrauProof/tile*.bin; do
        cmp "$t" "$burrau/BurrauProof/${t##*/}"
    done
}
compare_inputs
export LEAN_PATH="$run/lib:$paths:$burrau:$right"
if [[ "${1:-all}" != replay ]]; then
    lean --version
    for family in Ephem Drive Bravo; do
        { cat "$family.list"; echo "${family}Audit"; } | while IFS= read -r mod; do
            rel=${mod//.//}
            echo "Building $mod"
            lean -j1 -DwarningAsError=true -o "lib/$rel.olean" "$rel.lean"
        done
    done
    lean -j1 -DwarningAsError=true BravoInspect.lean
    echo 'Build and axiom check passed.'
fi
if [[ "${1:-all}" != build ]]; then
    leanchecker --verbose --fresh BravoAudit
    echo 'Fresh kernel replay passed.'
fi
compare_inputs
check_sources
echo 'Source and tile comparisons passed.'
