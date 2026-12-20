"""Repeat the small modular comparisons on page 11 of EqualSteps.pdf.

This is an optional check, independent of the Bezout witnesses used in Lean.
Run with python-flint 0.9.0 and assertions enabled.
"""
from math import lcm
from flint import fmpz_poly as Poly, nmod_poly
from tables import slanted, t, r
from straight import split, refined


def residue(F, i):
    """Integral primitive part with positive leading coefficient, reduced mod 101."""
    coeffs = F.to_dict()
    assert all(all(k == i or n == 0 for k, n in enumerate(key)) for key in coeffs)
    scale = lcm(*(int(c.q) for c in coeffs.values()))
    a = [0] * (F.degrees()[i] + 1)
    for key, c in coeffs.items():
        a[key[i]] = int(c * scale)
    A = Poly(a)
    d = int(A.content()) * (1 if a[-1] > 0 else -1)
    b = nmod_poly([x // d for x in a], 101)
    assert b.degree() == A.degree()
    print(f"degree {b.degree():2}: {int(b[b.degree()]):2} {int(b(0)):2} {int(b(1)):2}")
    return b


def compare(f, g, i):
    a, b = residue(f, i), residue(g, i)
    if a.degree() < b.degree():
        a, b = b, a
    degrees = []
    while b:
        a, b = b, a % b
        degrees.append(b.degree())
    assert a.degree() == 0
    print("remainder degrees", *degrees[:-1], "zero")


def main():
    if not __debug__:
        raise SystemExit("Enable assertions for this check.")
    _, _, a, _ = slanted()
    R = (t-2)*(85*t-33)
    compare(*(a[8].resultant(a[i], 3)/R**12 for i in (9, 10)), 0)
    g, _, _, _, _, j, k, *_ = refined(split())
    factor = (r+1)*(r*(r-1)*(22*r+63)*(63*r+22))**8
    compare(g.resultant(j, 0)/factor, g.resultant(k, 0)/factor, 5)
    compare(g.subs({5: 1})/(t-1), j.subs({5: 1}), 0)
    print("PASS all three coprimality tests")


if __name__ == "__main__":
    main()
