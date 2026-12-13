"""Cross-check the actual Lean program against Hamiltonian differences.

The reference uses rational series convolution and the even powers of
the clock factor, with neither the interpolation nodes nor the lag term.
"""

import sys
from pathlib import Path

from cases import examples
from equations import gradient_field, require
from flint import fmpq as Q
from recurrence import convolution


def generate():
    lines = []
    for ex in examples():
        m = ex.system
        values = tuple(Q(1) / q for q in m.m) + m.c + (m.e, m.width) + ex.initial
        require(
            len(values) == 34 and all(isinstance(q, Q) for q in values), "seed format"
        )
        lines.append(" ".join(str(a) for q in values for a in (q.p, q.q)))
    print("\n".join(lines))


def parse(line):
    ns = list(map(int, line.split()))
    require(len(ns) == 52 and all(t > 0 for t in ns[1::2]), "malformed row")
    return tuple(Q(a, b) for a, b in zip(ns[::2], ns[1::2], strict=True))


def test(path, n):
    raw = path.read_text().splitlines()
    require(len(raw) == 4 * (n + 2), "unexpected row count")
    controls = 0
    for i, ex in enumerate(examples()):
        a = raw[i * (n + 2) : (i + 1) * (n + 2)]
        f = parse(a[0])
        y = [parse(t) for t in a[1:]]
        g = gradient_field(ex.system, ex.initial)
        w = convolution(ex, n)
        require(f == g, "field disagreement for " + ex.label)
        for k, row in enumerate(w):
            require(y[k] == row, f"{ex.label} coefficient {k} disagrees")
        if n >= 3:
            require(any(t for t in f), "stationary control")
            require(tuple(-t for t in g) != f, "field sign control")
            bad = list(y[0])
            bad[1] += Q(1, 2**110)
            require(bad != list(w[0]), "undetected seed corruption")
            # Drop the lag at n=2. The row must change by a_1/3.
            bad3 = tuple(t - q / 3 for t, q in zip(w[3], w[1], strict=True))
            require(y[3] != bad3, "undetected lag deletion")
            controls += 3
        print(
            ex.label,
            "field entries",
            len(g),
            "jet entries",
            len(w) * 26,
            "last numerator or denominator bits",
            max(int(abs(a)).bit_length() for q in y[-1] for a in (q.p, q.q)),
        )
    print(
        "Lean vs Hamiltonian exact, fields",
        4 * 26,
        "coefficients",
        4 * (n + 1) * 26,
        "mutations",
        controls,
    )


if __name__ == "__main__":
    if sys.argv[1:] == ["--seed"]:
        generate()
    else:
        require(
            len(sys.argv) in (2, 3), "supply --seed, or output file and optional degree"
        )
        n = int(sys.argv[2]) if len(sys.argv) == 3 else 8
        require(n >= 3, "at least degree three for controls")
        test(Path(sys.argv[1]), n)
