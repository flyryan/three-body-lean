#!/usr/bin/env python3
"""Reconstruct the seven generated Lean files and both Bezout lists.

Run python3 -B checks/research/impact_tables.py from the repository root.
All generated files go to a temporary directory. This checks reproducibility
from the supplied integer lists. Lean independently verifies their meaning.
"""
from pathlib import Path
from subprocess import check_output
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent


def run(name, *args):
    return check_output([sys.executable, "-B", str(HERE / name), *map(str, args)],
                        cwd=ROOT)


def main():
    with TemporaryDirectory() as tmp:
        out = Path(tmp)
        run("impact_critical.py", HERE / "optimum_full.json", out)
        run("impact_support.py", HERE / "optimum_support.json", out)
        run("impact_frobenius.py", 71, "ThreeBody/SpatialCriticalResidues.lean", out)
        run("impact_frobenius.py", 1733, out / "opt401.json", out)
        names = [f"SpaceRarityJoin{p}" for p in "PUVWS"]
        names += ["SpaceRarityPack71", "SpaceRarityPack1733"]
        for name in names:
            rel = Path("ThreeBody") / (name + ".lean")
            if (out / rel).read_bytes() != (ROOT / rel).read_bytes():
                raise ValueError(f"Unexpected table in {rel}")
            print(f"Matched {rel}")
        rows = run("impact_bezout.py").strip().split(b"\n\n")
        src = (ROOT / "ThreeBody/SpatialCriticalBezout.lean").read_bytes()
        if len(rows) != 2 or any(not row or src.count(row) != 1 for row in rows):
            raise ValueError("Unexpected Bezout lists")
        print("Matched both Bezout lists")


if __name__ == "__main__":
    main()
