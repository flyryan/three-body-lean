#!/usr/bin/env bash
# From albouy/Wintner, use lake env bash paired/verify.sh.
set -euo pipefail
cd "$(dirname "$0")/.."
src=$PWD
export LEAN_NUM_THREADS=1
check_sources() {
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum -c paired/Sources.sha256
    else
        shasum -a 256 -c paired/Sources.sha256
    fi
}
check_sources
mkdir -p build
folder=$(mktemp -d "$src/build/paired.XXXXXXXX")
printf 'Clean output directory %s\n' "$folder"
export LEAN_PATH="$folder:${LEAN_PATH:?Run with lake env}"
lean --version
# Preserve the module names and keep the original Wintner build separate.
while IFS= read -r name; do
    file="${name//.//}.lean"
    if [[ -f "paired/$file" ]]; then
        prefix=paired/
        test ! -f "$file"
    else
        prefix=
    fi
    mkdir -p "$folder/${file%/*}"
    cp "$prefix$file" "$folder/$file"
done < paired/proof.list
cp paired/AuditTern.lean paired/Inspect.lean "$folder/"
# Using a root argument keeps the relative parts of lake's LEAN_PATH intact.
while IFS= read -r name; do
    file="$folder/${name//.//}"
    echo "Checking $name"
    lean -j1 -DwarningAsError=true -R "$folder" -o "$file.olean" "$file.lean"
done < paired/proof.list
lean -j1 -DwarningAsError=true -R "$folder" -o "$folder/AuditTern.olean" "$folder/AuditTern.lean"
lean -j1 -DwarningAsError=true -R "$folder" "$folder/Inspect.lean"
echo "Replaying the full proof and all its imports."
leanchecker --verbose --fresh AuditTern
check_sources >/dev/null
echo "Clean build, axiom check and fresh kernel replay passed."
