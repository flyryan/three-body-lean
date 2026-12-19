#!/usr/bin/env bash
# Run from the package directory with lake env bash verify.sh.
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
d="$(mktemp -d "$PWD/build/check.XXXXXXXX")"
printf 'Using clean output directory %s\n' "$d"
export LEAN_PATH="$d:${LEAN_PATH:?run under lake env}"
while IFS= read -r name; do
  printf 'Checking %s\n' "$name"
  file="${name//.//}"
  mkdir -p "$d/${file%/*}"
  lean -j1 -DwarningAsError=true -o "$d/$file.olean" "$file.lean"
done < proof.list
lean -j1 -DwarningAsError=true -o "$d/AuditBank.olean" AuditBank.lean
lean -j1 -DwarningAsError=true Inspect.lean
echo 'Replaying all dependencies of AuditBank from scratch.'
leanchecker --verbose --fresh AuditBank
echo 'Clean compilation, dependency audit and fresh kernel replay passed.'
