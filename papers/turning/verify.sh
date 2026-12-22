#!/usr/bin/env bash
# Run with "bash verify.sh" from this folder. --inventory uses Python 3 alone.
set -euo pipefail
umask 077
here=$(cd "$(dirname "$0")" && pwd -P)
cd "$here"
case "${1:-}" in
    ''|--inventory) ;;
    *) echo 'Usage: bash verify.sh [--inventory]' >&2; exit 2 ;;
esac
test "$#" -le 1
python3 - <<'PY'
from hashlib import sha256
from pathlib import Path
import tarfile
def require(ok, msg):
    if not ok:
        raise SystemExit(msg)
def digest(p): return sha256(p.read_bytes()).hexdigest()
archive, ledger = Path('Wintner.tar.gz'), Path('proof.sha256')
require(digest(archive) == '4ec586a4a80aef4433f72f24d0acb51e8155b1f4799e3dbf235233d193471064', 'Archive digest differs')
require(digest(ledger) == 'd92c31623657e069bdfb9e13d8dfa24473d7b43078ef1a8d85126c5931e76592', 'Inventory digest differs')
files = {}
for line in ledger.read_text().splitlines():
    h, name = line.split('  ', 1)
    files['albouy/Wintner/'+name] = h
require(len(files) == 2197, 'Inventory count differs')
with tarfile.open(archive, 'r:gz') as src:
    for m in src:
        require(not m.name.startswith('/') and '..' not in m.name.split('/'), m.name)
        if m.isdir(): continue
        require(m.isfile() and m.name in files, 'Unexpected entry '+m.name)
        require(files.pop(m.name) == sha256(src.extractfile(m).read()).hexdigest(), 'Changed '+m.name)
require(not files, 'Missing files')
print('All 2,197 Wintner files match the independently checked revision e8e367d6e173816caf75ca6ff7b652ffd877c442.')
PY
if [ "${1:-}" = --inventory ]; then exit 0; fi
# Keep the private working tree and all verification logs on exit.
work=$(mktemp -d "$here/replay.XXXXXXXX")
printf 'Working directory %s\n' "$work"
tar -xzf Wintner.tar.gz -C "$work"
cd "$work/albouy/Wintner"
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=1
lake exe cache get
lake env lean --version | tee "$work/version.log"
grep -F 'version 4.36.0,' "$work/version.log" >/dev/null
run_stage() {
    local name=$1 script=$2 root=$3
    shift 3
    lake env bash "$script" "$@" 2>&1 | tee "$work/$name.log"
    latest=$(sed -n 's/^Output directory //p' "$work/$name.log")
    test -n "$latest" && test -f "$latest/$root.olean" || { echo "Missing output for $root" >&2; return 1; }
}
profiles=uneven/masses/spacing/profiles
run_stage uneven uneven/verify.sh UnevenAudit
D=$latest
run_stage masses uneven/masses/verify.sh PairedAudit "$D"
M=$latest
run_stage spacing uneven/masses/spacing/verify.sh BalanceAudit "$D" "$M"
S=$latest
run_stage profiles "$profiles/verify.sh" ZeroAudit "$D" "$M" "$S"
P=$latest
run_stage finite "$profiles/finite/verify.sh" FibreAudit "$D" "$M" "$S" "$P"
F=$latest
run_stage sites "$profiles/finite/sites/verify.sh" ClusterAudit "$D" "$M" "$S" "$P" "$F"
printf 'All six stages passed. Logs are in %s\n' "$work"
