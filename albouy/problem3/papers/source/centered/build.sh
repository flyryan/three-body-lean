#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out="${1:-build}"
mkdir -p "$out"
export SOURCE_DATE_EPOCH=1797552000 TZ=UTC
tectonic -Z deterministic-mode --keep-logs --outdir "$out" Centered.tex
if grep -En 'Undefined control sequence|undefined references|Missing character|Overfull |Underfull |LaTeX Warning:|LaTeX Font Warning:|Package hyperref Warning:' "$out/Centered.log"; then
    printf '%s\n' 'Please review the typesetting log.' >&2
    exit 1
fi
pdfinfo "$out/Centered.pdf" | grep -E 'Pages:|Page size:|File size:'
