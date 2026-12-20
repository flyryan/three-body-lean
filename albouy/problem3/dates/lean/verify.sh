#!/usr/bin/env bash
# Run under lake env in the accompanying ordinary/lean project.
set -euo pipefail
cd "$(dirname "$0")"
here="$PWD"
base="$(cd ../../ordinary/lean && pwd)"
clock="$(cd ../../time/lean && pwd)"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
check() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum -c "$1" >/dev/null
  else
    shasum -a 256 -c "$1" >/dev/null
  fi
}
verify_sources() {
  check Sources.sha256
  (cd "$clock"
   echo '7c2c66f7bb19106937b402ee7f91371d6e2b8be54dbcbf399c3e68ba21090963  Sources.sha256' | check -
   check Sources.sha256)
  (cd "$base"
   echo '303d665769437066aec7b70ec6def606e2a1dd859b3d0141a83d65cb889d69bf  Sources.sha256' | check -
   check Sources.sha256)
  echo 'Checked all three source inventories.'
}
if [ "$#" -gt 1 ]; then
  echo 'Expected at most the absolute path to an existing ordinary build.' >&2
  exit 2
fi
verify_sources
lean --version
mkdir -p .work
dest=$(mktemp -d "$here/.work/rebuild.XXXXXXXX")
printf 'New output at %s\n' "$dest"
export LEAN_PATH="$dest:${LEAN_PATH:?run under lake env}"
if [ "$#" = 0 ]; then
  (
    cd "$base"
    while read -r dir name; do
      echo "Checking $dir/$name.lean"
      lean -j2 -DwarningAsError=true -R "$dir" -o "$dest/$name.olean" "$dir/$name.lean"
    done < modules.txt
    lean -j1 -DwarningAsError=true -R proof proof/Scan.lean
  )
else
  old="$(cd "$1" && pwd)"
  while read -r dir name; do
    if [ ! -s "$old/$name.olean" ]; then
      echo "Missing $old/$name.olean" >&2
      exit 1
    fi
  done < "$base/modules.txt"
  export LEAN_PATH="$dest:$old:$LEAN_PATH"
fi
(
  cd "$clock"
  while read -r name; do
    echo "Checking proof/$name.lean"
    lean -j1 -DwarningAsError=true -R proof -o "$dest/$name.olean" "proof/$name.lean"
  done < modules.txt
)
while read -r name; do
  echo "Checking proof/$name.lean"
  lean -j1 -DwarningAsError=true -R proof -o "$dest/$name.olean" "proof/$name.lean"
done < modules.txt
lean -j1 -DwarningAsError=true -R proof -o "$dest/VerifiedDates.olean" proof/VerifiedDates.lean
leanchecker --verbose --fresh VerifiedDates
verify_sources
echo 'Several-date comparison passed compilation, axiom checks and fresh replay.'
