"""Produce finite, rounded N × 26 tables and blinded physical-time queries.

Each row of the table is checked against its Arb enclosure before export.
The coefficient evaluator sees only rounded data. Reference brackets and
positions are reserved for comparison after each adaptive search.
"""

import argparse
from pathlib import Path

from cases import examples
from certify import PRECISION, TERMS, coordinates, horner, jets, radius, run
from equations import flatten, require
from flint import arb as R
from flint import ctx
from flint import fmpq as Q

K = 550
RESOLUTION = K + 2
REFERENCE = 160


def grid(x, bits):
    m, e = x.mid().man_exp()
    b = int(e) + bits
    n = int(m) << b if b >= 0 else int(m) >> -b
    require(
        abs(x - R(Q(n, 1 << bits))) < R(Q(1, 1 << (bits - 2))),
        "rounding exceeds budget",
    )
    return n


def parse(x):
    a, _, b = x.partition("/")
    return Q(int(a), int(b or "1"))


def ints(*values):
    return " ".join(map(str, values))


def frac(*values):
    return ints(*(i for x in values for i in (x.p, x.q)))


def export(ex, info, directory):
    origin = tuple(R(x) for x in ex.initial)
    c = Q(1, 257) if ex.contact is not None else Q(0)
    if c:
        seed = jets(ex.system, origin, TERMS)
        error = R(0, R(radius(c, TERMS)))
        origin = tuple(x + error for x in horner(seed, -R(c)))
    rows = jets(ex.system, origin, TERMS)
    require(len(rows) == TERMS and all(len(r) == 26 for r in rows), "dimensions")
    coeff = [[grid(x, RESOLUTION) for x in row] for row in rows]
    m = ex.system.m
    eps = parse(info["max_position_error_requested"])
    lines = [
        ints(TERMS, K, RESOLUTION, REFERENCE, len(info["queries"])),
        frac(m[1] / sum(m), m[2] / sum(m), eps),
    ]
    lines.extend(ints(*row) for row in coeff)
    for query in info["queries"]:
        t, l, r = [parse(query[key]) for key in ("target", "left", "right")]
        expected = flatten(coordinates(ex.system, horner(rows, R((l + r) / 2))))
        lines.extend((frac(t, l, r), ints(*(grid(x, REFERENCE) for x in expected))))
    path = directory / (ex.label + ".packet")
    path.write_text("\n".join(lines) + "\n", encoding="ascii")
    print(
        ex.label, TERMS * 26, "coefficient entries verified at", K, "bits", flush=True
    )


if __name__ == "__main__":
    ctx.prec = PRECISION
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "directory", type=Path, help="where to save the four example tables"
    )
    args = parser.parse_args()
    args.directory.mkdir(parents=True, exist_ok=True)
    for ex in examples():
        export(ex, run(ex), args.directory)
