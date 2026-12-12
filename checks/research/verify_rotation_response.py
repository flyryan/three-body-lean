"""A two-parameter certificate for the rotation of a scattering orbit."""

from __future__ import annotations

import argparse
import sys
from dataclasses import replace
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src import rotation_response as rr
from src.validated_three_body import UnverifiedStep


def algebra():
    import sympy as s

    Y = s.symbols("x:4")
    P = s.symbols("p:4")
    H = s.symbols("h:4")

    def omega(x, y):
        return sum(x[j] * y[j + 1] - x[j + 1] * y[j] for j in (0, 2))

    def dot(x, y):
        return sum(a * b for a, b in zip(x, y))

    def dn(x, y):
        return s.Matrix(
            [
                2 * dot(x[:2], y[:2]) - 2 * dot(x[2:], y[2:]),
                2 * (dot(x[:2], y[2:]) + dot(x[2:], y[:2])),
                2 * (omega4(x, y) + omega4(y, x)),
            ]
        )

    def omega4(x, y):
        return x[0] * y[3] - x[1] * y[2]

    n = dn(Y, Y) / 2
    # Curvature relation, including radial errors without imposing constraints.
    lhs = n.dot(dn(Y, P).cross(dn(Y, H))) / 4
    rhs = dot(Y, Y) * (
        dot(Y, Y) * omega(P, H) - dot(Y, P) * omega(Y, H) + dot(Y, H) * omega(Y, P)
    )
    assert s.expand(lhs - rhs) == 0 and s.expand(lhs + rhs) != 0
    v, x, g, d, u, A, B = s.symbols("v x g d u A B")
    # Q=|P|^2-2V, G=|Y|^2-1, D=Y.P-v. The artificial
    # correction changes derivatives by terms divisible by G.
    Gdot = 2 * (d + v - (v + g) * (1 + g))
    Qdot = 2 * A + v * (x + 2 * u) - g * (d + v) - 2 * (A + (v + g) * u)
    Ddot = (
        x
        + 2 * u
        - (v + g) * (d + v)
        - u
        + v * (d + v) / 2
        - g * (1 + g) / 2
        - u
        + v**2 / 2
        - g / 2
    )
    mat = (
        s.Matrix((Gdot, Qdot, Ddot))
        .jacobian((g, x, d))
        .subs({g: 0, x: 0, d: 0, u: s.Rational(1, 2), v: -1})
    )
    assert mat == s.Matrix([[0, 0, 2], [0, -1, 0], [0, 1, s.Rational(1, 2)]])
    print("Exact curvature and constraint tests passed", flush=True)


def controls(state, angle, out):
    for rows, A in [
        (
            (
                replace(state[0], linear=(-state[0].linear[0], state[0].linear[1])),
                *state[1:],
            ),
            angle,
        ),
        (state, -angle),
        ((replace(state[0], err=F("1e-24")), *state[1:]), angle),
        (state, replace(angle, err=F("1e-39"))),
    ]:
        try:
            rr.prove(rows, A, out)
        except UnverifiedStep:
            continue
        raise AssertionError("Negative control accepted")
    print("Four controls rejected", flush=True)


def verify(refined=False, display=False):
    assert abs(rr.CENTER - rr.zs.CENTER) + F("3e-45") < F("2.5e-25")
    rows, rates = rr.row_bounds()
    print(
        "Unweighted and weighted contraction upper bounds",
        *(float(max(x / (r - v) for x, r in zip(rows, rates))) for v in [0, F(1, 8)]),
        flush=True,
    )
    kwargs = (
        dict(bits=428, seed_order=32, order=86, parts=43, factor=F(1, 2))
        if refined
        else {}
    )
    state, angle, out = rr.run(display=display, **kwargs)
    info = rr.prove(state, angle, out)
    print(
        "Sign margin, derivative margin, slope correction, stable variation, phase response",
        *map(float, info),
        flush=True,
    )
    controls(state, angle, out)
    print("ROTATION RESPONSE PASSED", flush=True)
    return info


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--refine", action="store_true", help="Repeat on the finer grid"
    )
    parser.add_argument(
        "--display", action="store_true", help="Show intermediate enclosures"
    )
    args = parser.parse_args()
    algebra()
    verify(False, args.display)
    if args.refine:
        verify(True, args.display)
