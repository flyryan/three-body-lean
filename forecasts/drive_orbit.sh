#!/bin/bash
# Numerical trajectory comparison. Not part of the formal proof.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .ephem
binary=$(mktemp .ephem/cartesian.XXXXXXXX)
trap 'rm -f "$binary"' EXIT
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra -pedantic drive_orbit.cpp -o "$binary"
python3 -IB - <<'PY' | "$binary"
from decimal import Decimal
from pathlib import Path
import re
values=re.findall(r"(-?\d+)/(\d+)",Path("Ephem/Fine.lean").read_text())
if len(values)!=20:raise ValueError("endpoint format")
for n,d in values[:18]:print(Decimal(n)/Decimal(d))
PY
