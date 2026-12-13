"""Audit the compiled interpolation-weight program against polynomial division."""

import sys
from math import factorial

from equations import require
from flint import fmpq as Q
from flint import fmpq_poly as P
from recurrence import weights


def main():
    tables = {}
    text = sys.stdin.read()
    for line in text.splitlines():
        n, j, a, b = map(int, line.split())
        row = tables.setdefault(n, {})
        require(j not in row and b > 0, "bad node record")
        row[j] = Q(a, b)
    require(set(tables) == set(range(13)) | {24, 72}, "missing table")
    total = outside = moments = 0
    for n, row in tables.items():
        m = 10 * n
        expected = weights(n)
        require(len(row) == len(expected) + 2, "wrong table size")
        for j, q in enumerate(expected):
            require(row[j] == q, f"bad weight at order {n}, index {j}")
        total += len(expected)
        moments += m + 1
        poly = P([1])
        for a in range(m + 1):
            poly *= P([-a, 1])
        for j in (m + 1, m + 9):
            require(
                row[j] == poly[n] * factorial(j - m - 1) / factorial(j),
                "off-grid convention",
            )
            outside += 1
    print(
        f"PASS {total} weights, {outside} out-of-grid indices, {moments} monomial moments."
    )


if __name__ == "__main__":
    main()
