#!/usr/bin/env bash
# From albouy/Wintner, supply the paired, arrival and triangles build directories in that order.
set -euo pipefail
cd "$(dirname "$0")/../.."
if [[ $# -ne 3 || ! -f "$1/Tern/Answer.olean" || ! -f "$1/AuditTern.olean" ]]; then
    echo "Pass the paired, arrival and triangles builds." >&2
    exit 2
fi
if [[ ! -f "$2/ParabolicEscape/Answer.olean" || ! -f "$2/AuditParabolicEscape.olean" ]]; then
    echo "The second directory should contain the completed arrival build." >&2
    exit 2
fi
extension=$(cd "$2" && pwd)
folder=$(cd "$1" && pwd)
check_sources() {
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum -c paired/Sources.sha256 paired/arrival/Arrival.sha256 paired/triangles/Triangles.sha256 paired/triangles/Determinant.sha256
    else
        shasum -a 256 -c paired/Sources.sha256 paired/arrival/Arrival.sha256 paired/triangles/Triangles.sha256 paired/triangles/Determinant.sha256
    fi
}
check_sources >/dev/null
while IFS= read -r name; do
    file="${name//.//}.lean"
    if [[ -f "paired/$file" ]]; then
        cmp "paired/$file" "$folder/$file"
    else
        cmp "$file" "$folder/$file"
    fi
done < paired/proof.list
while IFS= read -r name; do
    file="${name//.//}.lean"
    if [[ -f "paired/arrival/$file" ]]; then
        cmp "paired/arrival/$file" "$extension/$file"
    else
        cmp "$file" "$extension/$file"
    fi
done < paired/arrival/additions.list
src=paired/triangles
if [[ ! -f "$3/VelocityTriangle/Choice.olean" || ! -f "$3/AuditVelocityTriangle.olean" ]]; then
    echo "The third directory should contain the completed triangles build." >&2
    exit 2
fi
triangle=$(cd "$3" && pwd)
while IFS= read -r name; do
    file="${name//.//}.lean"
    cmp "$src/$file" "$triangle/$file"
done < "$src/additions.list"
out=$(mktemp -d "$PWD/build/determinant.XXXXXXXX")
printf 'New directory for the determinant test %s\n' "$out"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$out:$triangle:$extension:$folder:${LEAN_PATH:?Run with lake env}"
cp "$src/ProbeAlways.lean" "$out/"
lean -j1 -DwarningAsError=true -R "$out" -o "$out/ProbeAlways.olean" "$out/ProbeAlways.lean"
leanchecker --verbose --fresh ProbeAlways
check_sources >/dev/null
echo "The determinant test and fresh replay passed."
