"""Recompute the seven literal Lean tables in a private temporary directory.

From this directory use python -B regenerate.py with python-flint 0.9.0.
No files in the Lean package are changed. Computation can use substantial RAM.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import sys
if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
import tables
import bezout
import straight

names = ("InclinedDual", "InclinedTable", "LevelTable", "LevelLast",
         "LevelBothFirst", "LevelBothTable", "LevelEqualTable")


def verify(source):
    with TemporaryDirectory() as d:
        tables.BASE = Path(d)
        tables.slope()
        bezout.angle()
        straight.all_tables()
        for n in names:
            data = (Path(d) / (n + ".lean")).read_bytes()
            if data != (source / (n + ".lean")).read_bytes():
                raise ValueError("mismatch in " + n)
            print("OK", n, len(data), hashlib.sha256(data).hexdigest())
    print("Seven source tables reproduced byte for byte.")


if __name__ == "__main__":
    verify(Path(sys.argv[1]) if len(sys.argv) == 2
           else Path(__file__).resolve().parents[1] / "EqualStep")
