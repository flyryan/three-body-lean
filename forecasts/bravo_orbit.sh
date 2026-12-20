#!/bin/bash
# Diagnostics at the exact midpoint and six additional states.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .bravo
binary=$(mktemp .bravo/cartesian.XXXXXXXX)
trap 'rm -f "$binary"' EXIT
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -pedantic bravo_orbit.cpp -o "$binary"
"$binary" <<'EOF'
54.40551 46.93445 0
14.17660 .20695 0
11.86827 12.54617 0
2.87789 2.84841 0
-.77634 -.34605 0
-.51560 -.89291 0
EOF
