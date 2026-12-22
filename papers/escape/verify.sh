#!/usr/bin/env bash
# Run from this directory. Use "lake env bash verify.sh" for a complete check.
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C

verify_sources() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum -c Sources.sha256 >/dev/null
  else
    shasum -a 256 -c Sources.sha256 >/dev/null
  fi
  awk '{print "import " $0}' modules.txt | cmp - proof/FlyGroup720.lean
  awk 'NR==4426 && $0!="RateBoundAudit" {exit 1} END {if (NR!=4446) exit 1}' modules.txt
  head -n 4426 records/sources-720.sha256 | cmp - records/sources-715.sha256
  awk '{print $2}' records/sources-715.sha256 | cmp - <(head -n 4426 modules.txt | sed 's|^|proof/|;s|$|.lean|')
  awk '{print $2}' records/sources-720.sha256 | cmp - <({ cat modules.txt; echo Scan; } | sed 's|^|proof/|;s|$|.lean|')
  awk '$2 ~ /^proof\/.*\.lean$/ && $2!="proof/FlyGroup720.lean"' Sources.sha256 | sort | cmp - <(sort records/sources-720.sha256)
  printf '%s\n' 'Inputs match both source lists and the combined imports.'
}

case "$#" in
  0) action=full ;;
  1) action="$1" ;;
  *) echo 'Usage: lake env bash verify.sh | bash verify.sh --inputs | bash verify.sh --controls' >&2; exit 2 ;;
esac
verify_sources
case "$action" in
  --inputs) exit 0 ;;
  --controls)
    for f in checks/*.py; do
      echo "$f"
      python3 -IB "$f"
    done
    exit 0 ;;
  full) ;;
  *) echo "Unknown argument $action" >&2; exit 2 ;;
esac

export LEAN_NUM_THREADS=1
version=$(lean --version)
echo "$version"
[[ "$version" == *"version 4.36.0,"* ]]
mkdir -p .work
dest=$(mktemp -d "$PWD/.work/rebuild.XXXXXXXX")
export LEAN_PATH="$dest:${LEAN_PATH:?run under lake env}"
printf 'New output at %s\n' "$dest"
while IFS= read -r name; do
  printf 'Building %s\n' "$name"
  lean -j1 -DwarningAsError=true -R proof -o "$dest/$name.olean" "proof/$name.lean"
done < modules.txt
lean -j1 -DwarningAsError=true -DmaxRecDepth=16384 -R proof proof/Scan.lean | tee "$dest/scan.txt"
lean -j1 -DwarningAsError=true -DmaxRecDepth=16384 -R records records/Review720.lean | tee "$dest/independent-scan.txt"
for log in scan.txt independent-scan.txt; do
  # Order in a transitive import traversal may differ across environments.
  sed '$d' "$dest/$log" | sort | cmp - <(sed '$d' "records/$log" | sort)
  tail -1 "$dest/$log" | grep -F '32261 constants including 24905 theorem declarations.' >/dev/null
done
lean -j1 -DwarningAsError=true -R proof -o "$dest/FlyGroup720.olean" proof/FlyGroup720.lean
leanchecker --fresh --verbose FlyGroup720 2>&1 | tee "$dest/fresh.txt"
verify_sources
echo 'Compilation, both scans and fresh replay passed.'
