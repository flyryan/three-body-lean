#!/usr/bin/env bash
# Run from albouy/Wintner with lake env bash steps/verify.sh.
set -euo pipefail
cd "$(dirname "$0")/.."
check_sources() {
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum -c steps/Sources.sha256
    else
        shasum -a 256 -c steps/Sources.sha256
    fi
}
check_sources >/dev/null
export LEAN_NUM_THREADS=1
mkdir -p build
out=$(mktemp -d "$PWD/build/steps.XXXXXXXX")
echo "Equally spaced velocities build at $out"
export LEAN_PATH="$out:${LEAN_PATH:?Run with lake env}"
lean --version
while IFS= read -r src; do
    case "$src" in
        paired/triangles/*) file=${src#paired/triangles/} ;;
        paired/arrival/*) file=${src#paired/arrival/} ;;
        paired/*) file=${src#paired/} ;;
        diagram/*) file=${src#diagram/} ;;
        shear/*) file=${src#shear/} ;;
        steps/*) file=${src#steps/} ;;
        *) file=$src ;;
    esac
    mkdir -p "$out/${file%/*}"
    cp "$src" "$out/$file"
    echo "Checking $file"
    lean -j1 -DwarningAsError=true -R "$out" -o "$out/${file%.lean}.olean" "$out/$file"
done < steps/proof.list
cp steps/{ProgressionAudit,Inspect,StepsRun}.lean "$out/"
lean -j1 -DwarningAsError=true -R "$out" -o "$out/ProgressionAudit.olean" "$out/ProgressionAudit.lean"
lean -j1 -DwarningAsError=true -R "$out" "$out/Inspect.lean"
lean -j1 -DwarningAsError=true -R "$out" "$out/StepsRun.lean"
echo "Replaying the equal-step test and all its imports"
leanchecker --verbose --fresh ProgressionAudit
check_sources >/dev/null
echo "Clean compilation, axiom scan and kernel replay passed."
echo "Output directory $out"
