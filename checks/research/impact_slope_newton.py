"""Check both fixed-mass examples against the raw Newton coefficients.

Run python3 -B checks/research/impact_slope_newton.py from the project root.
All arithmetic is rational. We evaluate at the published dyadic centers.
The exact ties are at the nearby roots, as proved separately in Lean.
This check uses the three vector equations from impact_jets.py, with
a rational Gram matrix in place of orthonormal coordinates. No auxiliary
mass-balance or series output from the root validator is trusted.
"""

from fractions import Fraction as F
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

import impact_known
import impact_slope


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def newton(masses, z, p, y, speed_squared, shift, order):
    """Basis = outer location, incoming contact direction, outer velocity."""
    spec = spec_from_file_location("_impact_jets", Path(__file__).with_name("impact_jets.py"))
    jets = module_from_spec(spec)
    spec.loader.exec_module(jets)
    det = (1-z*z)*(speed_squared-p*p)-(y-p*z)**2
    check(1-z*z > 0 and det > 0, "nondegenerate spatial frame")
    gram = ((1, z, p), (z, 1, y), (p, y, speed_squared))

    def dot(x, b):
        return sum(x[i]*gram[i][j]*b[j] for i in range(3) for j in range(3))

    # All squared lengths use this metric. The angular checks in physical()
    # test vanishing of an exterior product, valid in any linear basis.
    jets.dot = dot
    first, second, third = (tuple(F(i == j) for j in range(3)) for i in range(3))
    gravity, bodies = jets.jacobi(masses, F(1), second, first, third, 5*shift/9, order)
    rows = jets.physical(masses, gravity, bodies)
    check(rows[0] == 1 and rows[3] == 2*p, "size and radial slope")
    return rows


def probe(case, order, rate):
    h, cusp, z, t, V, a, *extra = (F(q, 2**256) for q in case.SEED)
    p, y, w = extra or (F(0),)*3
    # Choose the outer reduced mass and contact scale to be 1.
    # Then G*(m2+m3)=2/9, and h=G*m1.
    q = 9*h/2
    masses = (1+q, (1+q)*41/(100*q), (1+q)*59/(100*q))
    _, b, c = masses
    actual = b*c/(b+c)
    tol = F(1, 2**230)
    check(abs(cusp-actual) < tol, "mass and cusp scales")
    u = newton(masses, z, p, y, V, a, order)
    v = newton(masses, t, p, w, V+2*actual*a, -a, order)
    diff = [a-b for a, b in zip(u, v)]
    check(max(map(abs, diff[:-1])) < tol, "agreement through prior order")
    check(case.LAST < 10**15*diff[-1] < case.LAST+1, "first split")
    check(rate[0] <= u[3] <= rate[1], "slope range")
    # Substituting the wrong exterior radial velocity spoils the third row.
    if p:
        bad = newton(masses, z, -p, y, V, a, 4)
        check(abs(bad[3]-u[3]) > F(9, 20), "velocity sign control")
    print(f"n={order}: orders 0..{order-1} agree within 2^-230 at the centers, "
          f"split {float(diff[-1]):.15g}, derivative {float(u[3]):.12g}")


def main():
    probe(impact_known, 20, (0, 0))
    probe(impact_slope, 19, (F(225, 1000), F(226, 1000)))


if __name__ == "__main__":
    main()
