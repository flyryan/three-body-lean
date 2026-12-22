"""Private specialization trial for central velocity pencils. Inexact as a proof.
Variables t = last deformation, p = pitch, z = squared axial offset,
m = signed scale, h = central acceleration shift. Time unit fixes lambda = 1.
"""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "ridge-probes"))
import jets
from flint import nmod_mpoly_ctx


def ring(prime):
    global prime0, C, t, p, z, m, h, e, one, zero
    prime0 = prime
    C = nmod_mpoly_ctx.get(["t", "p", "z", "m", "h", "e"], prime)
    t, p, z, m, h, e = C.gens()
    jets.one = one = 1 + 0 * t
    jets.zero = zero = 0 * t


def weights(X, H, L):
    P, Q, R, S, T, U = [one / (b - a) ** 2 for i, a in enumerate(X) for b in X[i + 1 :]]
    pf = P * U - Q * T + R * S
    A = [[0, -U, T, -S], [U, 0, -R, Q], [-T, R, 0, -P], [S, -Q, P, 0]]
    return [sum(x * (H - L * u) for x, u in zip(v, X)) / pf for v in A]


def rows(X=(0, 2, 3, 6), N=10, vertical=False, infinite=False):
    data = dict(
        v=X,
        T=one if vertical else t,
        P=p,
        Z=z,
        M=m,
        R=one,
        D=zero if vertical else one,
        masses=weights(X, one if infinite else h, zero if infinite else one),
    )
    lev = {
        n: F / m ** (1 if n % 2 else 2)
        for n, F in jets.expand(N - 2, B=zero, **data).items()
        if n >= 5
    }
    inc = {n: F / m for n, F in jets.expand(N - 2, B=one / 2, **data).items() if n >= 4}
    A, B = lev[5], lev[6]
    P = inc[4]
    J = A.subs({1: 0})
    assert A == J + p * P / 2
    k = B.derivative(1) / A.derivative(1)
    assert k.derivative(0) == 0
    g = B - k * A
    return P, J, g, k, lev, inc


def brief(x):
    return (len(x), x.degrees())


def summary():
    P, J, g, k, lev, inc = rows()
    print(P, J, g, k, sep="\n")
    print("P,J resultant", P.resultant(J, 4).factor())
    for j, seq in enumerate([lev, inc]):
        for n, x in seq.items():
            print(j, n, brief(x))


if __name__ == "__main__":
    ring(67)
    summary()
