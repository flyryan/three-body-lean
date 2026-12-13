"""Real-node interpolation and an independent Hamiltonian coefficient check."""

from functools import lru_cache
from math import factorial

from equations import add, field, gradient_field, require, scale
from flint import ctx
from flint import fmpq as Q
from flint import fmpq_poly as P
from flint import fmpq_series as S


@lru_cache(None)
def weights(n):
    m = 10 * n
    poly = P([1])
    for j in range(m + 1):
        poly *= P([-j, 1])
    ws = []
    for j in range(m + 1):
        factor, residual = divmod(poly, P([-j, 1]))
        require(not residual, "failed to divide out a node")
        ws.append(factor[n] / ((-1) ** (m - j) * factorial(j) * factorial(m - j)))
    # The full moment test verifies the extraction functional in every
    # monomial degree up to the product bound.
    for k in range(m + 1):
        require(
            sum(c * j**k for j, c in enumerate(ws)) == (1 if k == n else 0),
            f"moment mismatch at order {n}, degree {k}",
        )
    return tuple(ws)


def horner(rows, z):
    total = rows[-1]
    for row in reversed(rows[:-1]):
        total = add(scale(z, total), row)
    return total


def interpolation(example, degree):
    M = example.system
    rows = [example.initial]
    for n in range(degree):
        wave = tuple(Q(0) for _ in range(26))
        for j, c in enumerate(weights(n)):
            v = horner(rows, Q(j))
            wave = add(wave, scale(c, field(M, v)))
        lag = max(n - 1, 0)
        new = scale(Q(1, n + 1), add(scale(lag, rows[lag]), scale(M.width, wave)))
        rows.append(new)
    return rows


def jets(rows):
    ctx.cap = len(rows)
    return tuple(S(list(col)) for col in zip(*rows, strict=True))


def convolution(example, degree, rhs=gradient_field):
    # Direct expansion of the rational clock, using the coefficients of
    # delta/(1-z^2), independently of the lag recurrence.
    M = example.system
    rows = [example.initial]
    for n in range(degree):
        state = jets(rows)
        values = rhs(M, state)
        require(all(v.prec > n for v in values), "lost precision")
        next_row = tuple(
            M.width * sum(v[k] for k in range(n, -1, -2)) / (n + 1) for v in values
        )
        rows.append(next_row)
    return rows


def exact_agreement(example, order):
    a, b = interpolation(example, order), convolution(example, order)
    for k, (x, y) in enumerate(zip(a, b, strict=True)):
        require(x == y, f"{example.label} coefficient {k}: {x} != {y}")
    return b
