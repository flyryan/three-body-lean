#!/usr/bin/env bash
# From albouy/Wintner, supply the paired and arrival build directories in that order.
set -euo pipefail
cd "$(dirname "$0")/../.."
if [[ $# -ne 2 || ! -f "$1/Tern/Answer.olean" || ! -f "$1/AuditTern.olean" ]]; then
    echo "Pass the completed paired build, then the completed arrival build." >&2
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
        sha256sum -c paired/Sources.sha256 paired/arrival/Arrival.sha256 paired/triangles/Triangles.sha256
    else
        shasum -a 256 -c paired/Sources.sha256 paired/arrival/Arrival.sha256 paired/triangles/Triangles.sha256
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
out=$(mktemp -d "$PWD/build/triangles.XXXXXXXX")
printf 'New directory for the triangle criterion %s\n' "$out"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$out:$extension:$folder:${LEAN_PATH:?Run with lake env}"
while IFS= read -r name; do
    file="${name//.//}"
    mkdir -p "$out/${file%/*}"
    cp "$src/$file.lean" "$out/$file.lean"
    echo "Checking $name"
    lean -j1 -DwarningAsError=true -R "$out" -o "$out/$file.olean" "$out/$file.lean"
done < "$src/additions.list"
cp "$src/AuditVelocityTriangle.lean" "$src/Inspect.lean" "$out/"
lean -j1 -DwarningAsError=true -R "$out" -o "$out/AuditVelocityTriangle.olean" "$out/AuditVelocityTriangle.lean"
lean -j1 -DwarningAsError=true -R "$out" "$out/Inspect.lean"
echo "Replaying the prescribed triangle theorem and all its imports."
leanchecker --verbose --fresh AuditVelocityTriangle
check_sources >/dev/null
echo "Triangle criterion, axiom check and fresh kernel replay passed."
