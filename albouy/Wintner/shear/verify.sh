#!/usr/bin/env bash
# Run from albouy/Wintner with lake env bash shear/verify.sh.
set -euo pipefail
cd "$(dirname "$0")/.."
check_sources() {
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum -c shear/Sources.sha256
    else
        shasum -a 256 -c shear/Sources.sha256
    fi
}
check_sources >/dev/null
export LEAN_NUM_THREADS=1
mkdir -p build
out=$(mktemp -d "$PWD/build/shear.XXXXXXXX")
echo "Collinear shear build at $out"
export LEAN_PATH="$out:${LEAN_PATH:?Run with lake env}"
lean --version
while IFS= read -r src; do
    case "$src" in
        shear/*) file=${src#shear/} ;;
        *) file=$src ;;
    esac
    mkdir -p "$out/${file%/*}"
    cp "$src" "$out/$file"
    echo "Checking $file"
    lean -j1 -DwarningAsError=true -R "$out" -o "$out/${file%.lean}.olean" "$out/$file"
done < shear/proof.list
cp shear/{AuditFirth,Inspect}.lean "$out/"
lean -j1 -DwarningAsError=true -R "$out" -o "$out/AuditFirth.olean" "$out/AuditFirth.lean"
lean -j1 -DwarningAsError=true -R "$out" "$out/Inspect.lean"
echo "Replaying the shear test and all its imports"
leanchecker --verbose --fresh AuditFirth
check_sources >/dev/null
echo "Clean compilation, axiom scan and kernel replay passed."
echo "Output directory $out"
