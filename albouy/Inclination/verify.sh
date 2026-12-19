#!/usr/bin/env bash
# Execute in the extracted package with lake env bash verify.sh.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
if command -v sha256sum >/dev/null 2>&1; then
  sha256sum -c Sources.sha256
else
  shasum -a 256 -c Sources.sha256
fi
lean --version
mkdir -p build
d="$(mktemp -d "$PWD/build/review.XXXXXXXX")"
mkdir "$d/Tilt"
export LEAN_PATH="$d:${LEAN_PATH:?run under lake env}"
while IFS= read -r mod; do
  printf 'Checking Tilt.%s\n' "$mod"
  lean -j1 -DwarningAsError=true -o "$d/Tilt/$mod.olean" "Tilt/$mod.lean"
done < all.list
lean -j1 -DwarningAsError=true -o "$d/AuditAll.olean" AuditAll.lean
lean -j1 -DwarningAsError=true Inspect.lean
echo 'Replaying all dependencies of AuditAll from scratch.'
leanchecker --verbose --fresh AuditAll
echo 'Clean compilation, dependency audit and fresh kernel replay passed.'
