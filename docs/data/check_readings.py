"""Check the reported encounter table using exact rational arithmetic.

Run with Python 3.10 or later. This checks the supplied numbers and the
inputs to SevenCube.lean. It does not integrate Newton's equations or
establish the error estimates stored in the table.
"""

from fractions import Fraction
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
DIGEST = "2166b6884ce5d94168b804ea3f54c09987b5d97255fb165679dd81cada6ed8d0"
SCALE = 2**224
DYADIC = 2**128
COORDINATES = (3, 6, 7, *range(12, 21))
MONOMIALS = tuple(
    k for k, (i, j) in enumerate(combinations_with_replacement(range(22), 2))
    if i in COORDINATES and j in COORDINATES
)
CENTER = (
    1, 3, 0, -2, -1, 0, 1, -1, 0,
    Fraction(1, 10**6), 0, Fraction(1, 1000),
    Fraction(-3, 4 * 10**6), 0, Fraction(-1, 500),
    0, 0, Fraction(1, 1000), 3, 4, 5, 1,
)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def read_rows():
    raw = (HERE / "response_cube.json").read_bytes()
    check(sha256(raw).hexdigest() == DIGEST, "Unexpected coefficient file")
    table = json.loads(raw)
    check(table["bits"] == 224 and Fraction(table["radius"]) == Fraction(1, 65536),
          "Wrong scale or input radius")
    check(tuple(map(Fraction, table["center"])) == CENTER, "Wrong reference state")
    check(len(table["events"]) == 7, "Wrong encounter count in the input file")
    rows = []
    for i, event in enumerate(table["events"]):
        check(event["pair"] == [1 - i % 2, 2], "Wrong pair label")
        for item in ("time", "distance"):
            row = event[item]
            check(len(row["linear"]) == 22 and len(row["quadratic"]) == 253,
                  "Missing coefficients")
            check(all(x >= 0 for x in row["errors"]), "Negative coefficient bound")
            check(all(x >= 0 for _, x in row["complex_cubic"] + row["real_error"]),
                  "Negative remainder bound")
            rows.append(row)
    return rows


def check_lean_inputs(rows):
    source = (HERE.parents[1] / "ThreeBody" / "SevenCube.lean").read_text()
    expected_order = rows[::2] + rows[1::2]
    expected = [
        (row["constant"], sum(map(abs, row["linear"])),
         sum(map(abs, row["quadratic"])), dict(row["real_error"])[16])
        for row in expected_order
    ]
    block = source.split("def time :", 1)[1].split("def Matches ", 1)[0]
    before, after = block.split("def distance :", 1)
    check(before.count("⟨") == after.count("⟨") == 7, "Wrong Lean row structure")
    matches = re.findall(r"⟨(-?\d+),\s*(\d+),\s*(\d+),\s*(\d+)⟩", block)
    check([tuple(map(int, v)) for v in matches] == expected, "Lean summary mismatch")
    print("All 14 summaries in SevenCube.lean match the table.")


def inverse(matrix):
    """Gauss-Jordan elimination with rational pivots, before dyadic rounding."""
    n = len(matrix)
    a = [
        list(map(Fraction, row)) + [Fraction(i == j) for j in range(n)]
        for i, row in enumerate(matrix)
    ]
    for i in range(n):
        pivot = next((k for k in range(i, n) if a[k][i]), None)
        check(pivot is not None, "Singular selection")
        a[i], a[pivot] = a[pivot], a[i]
        divisor = a[i][i]
        a[i] = [v / divisor for v in a[i]]
        for k in range(n):
            if i != k:
                multiplier = a[k][i]
                a[k] = [x - multiplier * y for x, y in zip(a[k], a[i], strict=True)]
    check(all(a[i][j] == (i == j) for i in range(n) for j in range(n)),
          "Elimination did not leave the identity")
    return [row[n:] for row in a]


def dot(row, column):
    return sum(x * y for x, y in zip(row, column, strict=True))


def estimates(rows, indices):
    """Bound the error of the proposed inverse on each of three boxes."""
    selected = [rows[i] for i in indices]
    linear = [[row["linear"][j] for j in COORDINATES] for row in selected]
    quad = [[row["quadratic"][j] for j in MONOMIALS] for row in selected]
    product_scale = DYADIC * SCALE
    approx = [
        [round(product_scale * value) for value in row]
        for row in inverse(linear)
    ]
    err1 = [row["errors"][1] for row in selected]
    err2 = [row["errors"][2] for row in selected]
    # Pick the smallest supplied cubic coefficient valid through 2^(-20).
    tails = [min(v for j, v in row["complex_cubic"] if j <= 20) for row in selected]
    norm = Fraction(max(sum(map(abs, row)) for row in approx), DYADIC)
    q = {k: Fraction(0) for k in (25, 24, 21)}
    for i, row in enumerate(approx):
        mag = [abs(v) for v in row]
        residual = sum(
            abs(product_scale * (i == j) - dot(row, column))
            for j, column in enumerate(zip(*linear, strict=True))
        )
        constant = residual + dot(mag, err1)
        slope = 2 * (sum(abs(dot(row, col)) for col in zip(*quad, strict=True))
                     + dot(mag, err2))
        # Round the positive cubic contribution up to the next integer.
        quadratic = (27 * dot(mag, tails) + 3) // 4
        for k in q:
            den = 2**k
            check(3 * 2**20 <= 2 * den, "Cauchy circle outside the supplied radius")
            total = constant * den**2 + slope * den + quadratic
            q[k] = max(q[k], Fraction(total, den**2 * product_scale))
    return norm, q


def amplification(entry, k):
    norm, bounds = entry
    check(bounds[k] < 1, "Contraction test failed")
    return norm / (1 - bounds[k])


def main():
    rows = read_rows()
    check_lean_inputs(rows)
    check(len(MONOMIALS) == 78, "Wrong set of restricted quadratic coefficients")
    entries = {j: estimates(rows, j) for j in combinations(range(14), 12)}
    check(len(entries) == 91, "Missing selections")
    check(max(n for n, _ in entries.values()) < 55005, "Inverse norm too large")
    for k, q_limit, limit in [(25, Fraction(11, 50), 71000), (24, Fraction(3, 4), 200000)]:
        q = max(bounds[k] for _, bounds in entries.values())
        worst = max(amplification(entry, k) for entry in entries.values())
        check(q < q_limit and worst < limit, f"Failed the bounds for 2^-{k}")
        # Floating point is only used for display after the exact comparisons.
        print(f"91 choices at 2^-{k}    max q {float(q):.9f}    max L {float(worst):.6f}")

    limits = [1351, 703, 1142, 1385, 5610, 10323, 1279]
    for i, limit in enumerate(limits):
        index = tuple(j for j in range(14) if j // 2 != i)
        check(amplification(entries[index], 25) < limit, f"Missing pass {i+1} failed")
    first = entries[tuple(range(12))]
    check(first[1][21] < Fraction(27, 100) and amplification(first, 21) < 1743,
          "First six encounters failed")
    print("All seven whole-pass omissions and the first-six bound passed.")


if __name__ == "__main__":
    main()
