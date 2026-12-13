"""Evaluate the proved position search budget, with no trajectory input.

A floor is accepted only if its value is unique on the entire Arb ball.
The enormous term count is evaluated algebraically. No search is run.
"""

from dataclasses import dataclass

from equations import require
from flint import arb as R
from flint import ctx
from flint import fmpq as Q
from horizon import gain, radius, seven, smaller
from recenter import tight_terms


@dataclass(frozen=True)
class Budget:
    steps: int
    nodes: int
    bits: int
    terms: int
    trials: int
    cap: int
    total: int


def above(x):
    require(x > 0, "positive argument")
    n = x.floor().unique_fmpz()
    require(n is not None, "ambiguous floor")
    require(R(n) <= x < R(n + 1), "integer neighbors")
    return int(n) + 1


def forecast(bits):
    ctx.prec = bits
    p = seven(12)
    b = p.protection
    tol = Q(1, 10**6)
    steps = above(2 * p.reach / p.width + 1)
    req = smaller(R(1), smaller(b / 4, tol * (b / 2) ** 3 / 32))
    nodes = above(64 / req)
    h = R(1) / nodes
    span = smaller(p.width * h / 2, radius(p.weight, b / 2))
    gap = gain(b / 2) * span**3
    error = smaller(h, (b / 2) * gap / (2 * (1 + p.time)))
    precision = above(-error.log() / R(2).log())
    noise = R(Q(1, 2**precision))
    # Check all strict comparisons at the chosen precision directly.
    require(0 < h < R(1) / 12 and noise + 36 * h < req, "size margin")
    require(2 * (1 + p.time) * noise < b / 2 * gap, "clock margin")
    require((steps - 1) * p.width / 2 > p.reach, "coverage")
    order = tight_terms(precision, steps + 1)
    trials = 2 * (steps + 1) * (nodes + 1)
    cap = trials * 2 * (steps + 1) * order
    total = exhaustive(steps, nodes, precision)
    require(0 < total <= cap, "sum of term counts")
    return Budget(steps, nodes, precision, order, trials, cap, total)


def exhaustive(steps, nodes, precision):
    # The exact sum over the two directions, each node and both endpoints.
    # Sum j*(precision+9+ceil(j/16)) over j = 1..steps+1 by groups of 16.
    count = steps + 1
    blocks, extra = divmod(count, 16)
    groups = (
        256 * blocks * (blocks + 1) * (2 * blocks + 1) // 6
        - 120 * blocks * (blocks + 1) // 2
    )
    groups += (blocks + 1) * (16 * blocks * extra + extra * (extra + 1) // 2)
    return (
        4 * (nodes + 1) * ((max(precision, 4) + 9) * count * (count + 1) // 2 + groups)
    )


def main():
    for steps in (*range(65), 129, 400):
        for precision in (1, 4, 63, 80):
            direct = sum(2 * j * tight_terms(precision, j) for j in range(1, steps + 2))
            require(exhaustive(steps, 7, precision) == 16 * direct, "finite sum")
    first = forecast(20000)
    second = forecast(32000)
    require(first == second, "precision checks")
    require(first.bits == 19617, "state precision")
    require(10**4681 < first.steps < 2 * 10**4681, "step count")
    require(4 * 10**14659 < first.cap < 5 * 10**14659, "term count bound")
    for key, n in vars(first).items():
        print(key, n if n < 10**12 else R(n).str(16))
    print("All finite budget and precision checks passed.")


if __name__ == "__main__":
    main()
