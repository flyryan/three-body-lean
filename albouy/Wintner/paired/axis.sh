#!/usr/bin/env bash
# From albouy/Wintner, pass the directory printed by "lake env bash paired/verify.sh".
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ $# -ne 1 || ! -f "$1/Tern/Answer.olean" || ! -f "$1/AuditTern.olean" ]]; then
    echo "Pass one completed paired build directory." >&2
    exit 2
fi
folder=$(cd "$1" && pwd)
check_sources() {
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum -c paired/Sources.sha256 paired/Endpoint.sha256
    else
        shasum -a 256 -c paired/Sources.sha256 paired/Endpoint.sha256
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
out=$(mktemp -d "$PWD/build/axis.XXXXXXXX")
printf 'New directory for axis statement %s\n' "$out"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$out:$folder:${LEAN_PATH:?Run with lake env}"
cp paired/ProbeEndpoint.lean "$out/"
lean -j1 -DwarningAsError=true -R "$out" -o "$out/ProbeEndpoint.olean" "$out/ProbeEndpoint.lean"
leanchecker --verbose --fresh ProbeEndpoint
check_sources >/dev/null
echo "The limiting axis and pointwise alignment passed."
