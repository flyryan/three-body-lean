#!/usr/bin/env bash
# From albouy/Wintner, pass the directory printed by "lake env bash paired/verify.sh".
set -euo pipefail
cd "$(dirname "$0")/../.."
if [[ $# -ne 1 || ! -f "$1/Tern/Answer.olean" || ! -f "$1/AuditTern.olean" ]]; then
    echo "Pass one completed paired build directory." >&2
    exit 2
fi
folder=$(cd "$1" && pwd)
check_sources() {
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum -c paired/Sources.sha256 paired/arrival/Arrival.sha256
    else
        shasum -a 256 -c paired/Sources.sha256 paired/arrival/Arrival.sha256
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
src=paired/arrival
out=$(mktemp -d "$PWD/build/arrival.XXXXXXXX")
printf 'New directory for existence proof %s\n' "$out"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$out:$folder:${LEAN_PATH:?Run with lake env}"
while IFS= read -r name; do
    file="${name//.//}"
    mkdir -p "$out/${file%/*}"
    if [[ -f "$src/$file.lean" ]]; then
        cp "$src/$file.lean" "$out/$file.lean"
    else
        cp "$file.lean" "$out/$file.lean"
    fi
    echo "Checking $name"
    lean -j1 -DwarningAsError=true -R "$out" -o "$out/$file.olean" "$out/$file.lean"
done < "$src/additions.list"
cp "$src/AuditParabolicEscape.lean" "$src/Inspect.lean" "$out/"
lean -j1 -DwarningAsError=true -R "$out" -o "$out/AuditParabolicEscape.olean" "$out/AuditParabolicEscape.lean"
lean -j1 -DwarningAsError=true -R "$out" "$out/Inspect.lean"
echo "Replaying the mass criterion and all its imports."
leanchecker --verbose --fresh AuditParabolicEscape
check_sources >/dev/null
echo "Construction, axiom check and fresh kernel replay passed."
