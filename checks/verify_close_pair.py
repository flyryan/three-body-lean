"""Enclose the boundary spacing for a very close pair.

The independent variable is sigma with dt/dsigma = r**2. The physical left
gap is r**2 and L is r times the relative tilt. This chart stays regular even
where the limiting unperturbed gap vanishes. The first zero must precede
a physical collision. All sign, width and comparison tests use rational or
outward dyadic endpoints. See docs/ClosePair.md for the change of variables.
"""

from fractions import Fraction as F

from src.global_taylor import integrate_graph
from src.planar_regularized import _Graph
from src.real_bounds import pi
from src.validated_three_body import Interval as I
from src.validated_three_body import UnverifiedStep, _rational


def system(masses, fraction, gravity, bits):
    l, m, n = map(_rational, masses)
    e, G = _rational(fraction), _rational(gravity)
    if min(l, m, n, G) <= 0 or not 0 < e < 1:
        raise ValueError("Positive masses and gravity, fraction in (0,1) required")
    s, lam = G * (l + m), G * n
    b = m / (l + m)
    beta = l * m * (l + m + n) / (n * (l + m) ** 2)
    builder = _Graph(bits)
    variables = [builder.node("input", i) for i in range(12)]
    r, p, E, Y, V, L, D, w, iY, iA, iB, _ = variables
    # Y = e * distance from the outer body to the center of the close pair.
    # A = Y + e b r^2 and B = Y - e (1-b) r^2 are the scaled outer distances.
    # The i-prefix variables enclose the reciprocals of these three lengths.
    a = r * r
    da = 2 * r * p
    dY = a * V
    dA = dY + da * (e * b)
    dB = dY - da * (e * (1 - b))
    pull = (iB * iB - iA * iA) * (lam * e**2)
    field = (E + a * pull) * F(1, 2)
    dV = a * ((1 - b) * iA * iA + b * iB * iB) * (-(s + lam) * e**3)
    j = iY * iY * (beta * e**2)
    k = 1 + j * a * a
    dk_over_r = j * a * (4 * p - 2 * r * dY * iY)
    dw_over_r = Y * (iB * iB * iB - iA * iA * iA) * a * L * (lam * e**2)
    derivatives = (
        p,
        r * field,
        da * pull,
        dY,
        dV,
        D,
        L * field - dk_over_r * w - k * dw_over_r,
        r * dw_over_r,
        -iY * iY * dY,
        -iA * iA * dA,
        -iB * iB * dB,
        a,
    )
    Y0 = 1 - b * e
    initial = (1, 0, -s, Y0, 0, 1, 0, 0, 1 / Y0, 1, 1 / (1 - e), 0)
    return (
        tuple(builder.nodes),
        tuple(d.index for d in derivatives),
        tuple(I.point(i, bits) for i in initial),
        b,
    )


def bracket(step, rounds):
    """Find the first zero of L inside a cell known to be strictly decreasing."""
    lo, hi = F(0), F(1)
    for _ in range(rounds):
        mid = (lo + hi) / 2
        value = step.box(mid, mid)[5]
        if value.lo > 0:
            lo = mid
        elif value.hi < 0:
            hi = mid
        else:
            break
    if step.box(lo, lo)[5].lo <= 0 or step.box(hi, hi)[5].hi >= 0:
        raise UnverifiedStep("Root bracket lost its endpoint signs")
    return lo, hi


def solve(masses, fraction, gravity=1, *, width=F(1, 16), order=34, bits=208, budget=240):
    """Return enclosures for the final fraction, physical time and left gap."""
    e = _rational(fraction)
    nodes, outputs, state, b = system(masses, e, gravity, bits)
    width = _rational(width)
    if width <= 0 or bits < 96 or order < 10:
        raise ValueError("Use positive width, at least 96 bits and order at least 10")
    for attempt in range(1, budget + 1):
        try:
            (step,) = integrate_graph(
                nodes, outputs, state, width, 1, order, pieces=2, guard_bits=36
            )
        except UnverifiedStep:
            width /= 2
            continue
        box = step.box()
        end = step.endpoint()
        # Whole-cell separation of the outer body and of both scaled distances.
        if min(box[3].lo, (box[3] - box[0].square() * (e * (1 - b))).lo) <= 0:
            width /= 2
            continue
        if state[0].lo <= 0 or state[5].lo <= 0:
            raise UnverifiedStep("Unresolved sign at the start of a step")
        radial = box[0].lo > 0 or (box[1].hi < 0 and end[0].lo > 0)
        if radial and (box[5].lo > 0 or (box[6].hi < 0 and end[5].lo > 0)):
            state = end
            continue
        if box[6].hi < 0 and end[5].hi < 0:
            lo, hi = bracket(step, bits // 2)
            hit = step.box(lo, hi)
            if hit[0].lo <= 0 or not (radial or box[1].hi < 0):
                raise UnverifiedStep("Pair collision could precede the focus")
            a = hit[0].square()
            y = hit[3] + a * (e * b)
            return e * a * y.reciprocal(), hit[-1], a, attempt
        width /= 2
    raise UnverifiedStep("First zero unresolved within budget")


def require(condition, message):
    if not condition:
        raise UnverifiedStep(message)


def overlap(x, y):
    return x.lower <= y.upper and y.lower <= x.upper


def compare():
    """Check the regular chart against the unregularized fundamental matrix."""
    from src.brake_map import first_contact

    for masses, e in (
        ((1, 1, 1), F(1, 2)),
        ((3, 5, 4), F(1, 2)),
        ((1, 2, 7), F(1, 3)),
    ):
        ratio, time, gap, _ = solve(masses, e, width=F(1, 64), budget=400)
        independent = first_contact(
            (1, 1 / e, 1 / e**2), masses, bits=224, order=36, max_steps=384, rounds=69
        )
        gap2 = independent.gram[0].sqrt()
        ratio2 = gap2 * independent.gram[2].sqrt().reciprocal()
        for x, y in ((time, independent.time), (gap, gap2), (ratio, ratio2)):
            require(max(x.width, y.width) < F(1, 10**17), "Check too wide")
            require(overlap(x, y), "The two equations disagree")
    print("Two formulations agree on all three intervals in each of three examples.")


def measurements(masses, e, *, bits=208, order=34, width=F(1, 16)):
    l, m, n = masses
    x, t, gap, attempts = solve(masses, e, bits=bits, order=order, width=width)
    require(t.lo > 0 and x.lo > 0 and x.upper < 1 and gap.lo > 0, "Nonphysical result")
    s = l + m
    C = (pi(bits) * F(15 * n, 16 * s)).square()
    R = x * C.reciprocal() / e**7
    quadratic = (R - 1 - F(7, 2) * e) / e**2
    relative_time = t * I.point(2 * s, bits).sqrt() * 2 * pi(bits).reciprocal()
    correction = (relative_time - 1) / e**3 * F(16 * s, 11 * n)
    return (x, t, gap, R, quadratic, correction), attempts


def decimal_box(value, digits):
    """Decimal endpoints rounded outward using integer arithmetic."""
    scale = 10**digits

    def decimal(n):
        sign = "-" if n < 0 else ""
        a, b = divmod(abs(n), scale)
        return f"{sign}{a}.{b:0{digits}d}"

    lo = (scale * value.lo) >> value.bits
    hi = -((-scale * value.hi) >> value.bits)
    return f"[{decimal(lo)}, {decimal(hi)}]"


def main():
    compare()
    print("masses, initial fraction, final fraction, quadratic coefficient, time correction ratio, attempts")
    count = 0
    for masses in ((1, 1, 1), (3, 5, 4), (1, 2, 7)):
        for depth in (5, 7, 10, 14, 18):
            e = F(1, 2**depth)
            params = dict(bits=320, order=48, width=F(1, 32)) if depth >= 14 else {}
            row, attempts = measurements(masses, e, **params)
            x, t, gap, R, quadratic, correction = row
            require(x.width < x.lower / 10**11, "Insufficient relative precision")
            require(quadratic.width < F(1, 10**10), "Quadratic coefficient unresolved")
            # These windows test only the listed examples. The analytic
            # limits require no assumed sign or magnitude of the remainders.
            require(F(133, 16) < quadratic.lower <= quadratic.upper < F(133, 16) + 22*e,
                    "Unexpected spacing correction")
            require(1 < correction.lower <= correction.upper < 1 + 2*e,
                    "Unexpected time correction")
            if depth in (10, 18):
                second, _ = measurements(masses, e, bits=352, order=52, width=F(1, 64))
                require(all(overlap(a, b) for a, b in zip(row, second)), "Refinement mismatch")
            print(masses, e, decimal_box(x, 7 * depth // 3 + 10),
                  decimal_box(quadratic, 8), decimal_box(correction, 8), attempts)
            count += 1
    print(count, "close fractions checked. Six cases rechecked with smaller steps.")


if __name__ == "__main__":
    main()
