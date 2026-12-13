"""Reproduce every point in the comparison of 80-bit state bounds."""

from equations import require
from flint import arb as R
from flint import ctx
from flint import fmpq as Q
from recenter import M, P, tight_terms


def counts(m):
    # Find a candidate with logs, then prove the two neighboring inequalities
    # directly by interval arithmetic. The expression decreases strictly in N.
    q = R(Q(3**m - 1, 3**m + 1))
    tol = R(1) / 2**P
    lo = (tol * (1 - q) / 3).log() / q.log()
    candidate = lo.ceil().unique_fmpz()
    require(candidate is not None, "ambiguous count")
    first = int(candidate)
    require(3 * q ** (first - 1) / (1 - q) > tol, "predecessor")
    require(3 * q**first / (1 - q) < tol, "threshold")
    return first, m * tight_terms(P, m)


def main():
    ctx.prec = 192
    print("steps,single,moving")
    for m in range(1, M + 1):
        print(m, *counts(m), sep=",")
    require(counts(M) == (135687317688, 1820), "20-step comparison")


if __name__ == "__main__":
    main()
