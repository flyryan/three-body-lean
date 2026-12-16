#!/usr/bin/env python3
"""Emit integer polynomials for the critical-ratio check from signed lists.

The data are proposals only. The Lean proofs do not trust this generator.
A row stores the coefficients in order of increasing exponent.
"""
import argparse
import hashlib
import json
import math
from pathlib import Path

NS = "ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity"


def emit(name, row, output):
    lines = ["module\n", "public import ThreeBody.SpaceRarityJoinRoot\n",
             f"/-! # Integer data for the critical ratio, polynomial {name} -/",
             "@[expose] public section", f"namespace {NS}", "namespace Critical\n",
             f"def {name} : Place.Strip.Row := [",
             ",\n".join("  " + hex(a) for a in row), "]\n",
             f"lemma length_{name} : {name}.length={len(row)} := by decide +kernel\n",
             "end Critical", f"end {NS}", ""]
    content = "\n".join(lines).encode()
    target = output / f"SpaceRarityJoin{name}.lean"
    target.write_bytes(content)
    print(name, len(row), hashlib.sha256(content).hexdigest(), target)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    s, u, v = json.loads(args.source.read_text(encoding="utf-8"))
    d = math.gcd(*s)
    p = [a//d for a in s]
    w = [i*a for i, a in enumerate(s) if i]
    if (len(p), len(u), len(v), len(w)) != (402, 401, 401, 401):
        raise ValueError("Unexpected polynomial sizes")
    out = args.out / "ThreeBody"
    out.mkdir(parents=True, exist_ok=True)
    for name, row in zip("PUVW", (p, u, v, w)):
        emit(name, row, out)
    (args.out / "opt401.json").write_text(
        json.dumps([str(a) for a in p], indent=1) + "\n", encoding="ascii"
    )


if __name__ == "__main__":
    main()
