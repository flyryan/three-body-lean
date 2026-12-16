#!/usr/bin/env python3
"""Emit the last integer row supporting the critical-ratio certificate.

Run after impact_critical.py with the additional JSON file and the same
output directory. The final Lean calculation verifies the supplied row
against the equations independently of the row's origin.
"""

import argparse
import json
from pathlib import Path

from impact_critical import emit


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    (factor, row), = json.loads(args.source.read_text(encoding="ascii"))
    if factor != 1 or len(row) != 401 or any(type(x) is not int for x in row):
        raise ValueError("Unexpected support row")
    out = args.out / "ThreeBody"
    out.mkdir(parents=True, exist_ok=True)
    emit("S", row, out)


if __name__ == "__main__":
    main()
