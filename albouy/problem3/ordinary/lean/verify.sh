#!/usr/bin/env bash
# From the directory containing this file, use lake env bash verify.sh
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
if command -v sha256sum >/dev/null 2>&1; then
  sha256sum -c Sources.sha256
else
  shasum -a 256 -c Sources.sha256
fi
lean --version
mkdir -p .work
dest=$(mktemp -d "$PWD/.work/rebuild.XXXXXXXX")
export LEAN_PATH="$dest:${LEAN_PATH:?run under lake env}"
printf 'New output at %s\n' "$dest"
while read -r dir name; do
  echo "Checking $dir/$name.lean"
  lean -j2 -DwarningAsError=true -R "$dir" -o "$dest/$name.olean" "$dir/$name.lean"
done < modules.txt
lean -j1 -DwarningAsError=true -R proof proof/Scan.lean
target=$(tail -1 modules.txt | cut -d' ' -f2)
leanchecker --fresh --verbose "$target"
echo 'Compilation, axiom scan and fresh replay passed.'
if [[ "${NANODA:-0}" = 1 ]]; then
  cp nanoda.json "$dest/"
  roots=()
  while read -r root; do roots+=("$root"); done < roots.txt
  (cd "$dest"
   leanexport "$target" -- "${roots[@]}" > proof.ndjson
   nanoda_bin nanoda.json > nanoda.log
   grep -E '^Checked [0-9]+ declarations with no errors' nanoda.log
   echo 'Nanoda pass. See nanoda.log for the exported declarations.')
fi
