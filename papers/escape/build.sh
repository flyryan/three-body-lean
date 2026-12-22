#!/usr/bin/env bash
# Build the reader. No Lean installation is required.
set -euo pipefail
cd "$(dirname "$0")"
out="${1:-.work/paper}"
mkdir -p "$out"
export SOURCE_DATE_EPOCH=1797811200 TZ=UTC
tectonic -Z deterministic-mode --keep-logs --outdir "$out" Escape.tex
if grep -En 'Undefined control sequence|undefined references|Missing character|Overfull |Underfull |LaTeX Warning:|LaTeX Font Warning:|Package hyperref Warning:' "$out/Escape.log"; then
  echo "Please review the typesetting log." >&2
  exit 1
fi
printf 'Reader at %s/Escape.pdf\n' "$out"
