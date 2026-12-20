#!/usr/bin/env bash
# From albouy/Wintner, supply the paired, arrival, triangles and determinant build directories in that order.
set -euo pipefail
cd "$(dirname "$0")/../.."
if [[ $# -ne 4 || ! -f "$1/Tern/Answer.olean" || ! -f "$1/AuditTern.olean" ]]; then
    echo "Pass the paired, arrival, triangles and determinant builds." >&2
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
        sha256sum -c paired/Sources.sha256 paired/arrival/Arrival.sha256 paired/triangles/Triangles.sha256 paired/triangles/Determinant.sha256 paired/rotor/Rotor.sha256
    else
        shasum -a 256 -c paired/Sources.sha256 paired/arrival/Arrival.sha256 paired/triangles/Triangles.sha256 paired/triangles/Determinant.sha256 paired/rotor/Rotor.sha256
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
if [[ ! -f "$4/ProbeAlways.olean" ]]; then
    echo "The fourth directory should contain the completed determinant test." >&2
    exit 2
fi
det=$(cd "$4" && pwd)
cmp "$src/ProbeAlways.lean" "$det/ProbeAlways.lean"
src=paired/rotor
out=$(mktemp -d "$PWD/build/rotor.XXXXXXXX")
printf 'New directory for angular momentum %s\n' "$out"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$out:$det:$triangle:$extension:$folder:${LEAN_PATH:?Run with lake env}"
while IFS= read -r name; do
    file="${name//.//}"
    mkdir -p "$out/${file%/*}"
    cp "$src/$file.lean" "$out/$file.lean"
    echo "Checking $name"
    lean -j1 -DwarningAsError=true -R "$out" -o "$out/$file.olean" "$out/$file.lean"
done < "$src/additions.list"
cp "$src/AuditRotor.lean" "$src/Inspect.lean" "$out/"
lean -j1 -DwarningAsError=true -R "$out" -o "$out/AuditRotor.olean" "$out/AuditRotor.lean"
lean -j1 -DwarningAsError=true -R "$out" "$out/Inspect.lean"
echo "Replaying the angular momentum criterion and all its imports."
leanchecker --verbose --fresh AuditRotor
check_sources >/dev/null
echo "Angular momentum criterion, axiom check and fresh kernel replay passed."
