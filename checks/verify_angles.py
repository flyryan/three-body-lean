"""Check first alignment in a moving triangle with a close inner pair.

Masses are ordered (left inner, right inner, distant). The initial inner gap
is one. The third body starts at distance 1/e from the pair's center of mass,
in a direction with cosine c measured from the left-to-right inner vector.
The interval test refuses an unresolved crossing or an exact binary.
"""

from dataclasses import dataclass
from fractions import Fraction as F

from src.global_taylor import integrate_graph
from src.planar_regularized import PlanarSystem, _field_graph
from src.real_bounds import pi
from src.validated_three_body import Interval as I
from src.validated_three_body import UnverifiedStep, _rational, reciprocal_sqrt


@dataclass(frozen=True)
class Hit:
    side: int  # +1 for the right member in the middle and -1 for the left
    gap: I
    time: I
    steps: int


def require(condition, message):
    if not condition:
        raise UnverifiedStep(message)


def start(masses, e, c, gravity, bits):
    """Enclose exact rational e,c. The positive sine need not be rational."""
    l, m, n = map(_rational, masses)
    G = _rational(gravity)
    if not (min(l, m, n, G, e) > 0 and abs(c) < 1):
        raise ValueError("Require positive masses, gravity and e, and -1 < c < 1")
    a, b = l / (l + m), m / (l + m)
    # The outer vector is Y and the inner one is u^2, initially (1,0).
    # Use exact squared lengths for both inverse-distance coordinates.
    x = c / e
    r1 = reciprocal_sqrt(1 / e**2 + 2 * b * x + b**2, bits)
    r2 = reciprocal_sqrt(1 / e**2 - 2 * a * x + a**2, bits)
    energy = -G * l * m - G * l * n * r1 - G * m * n * r2
    system = PlanarSystem((l, m, n), G, energy)
    zero = I.point(0, bits)
    y = I.point((1 - c**2) / e**2, bits).sqrt()
    state = (I.point(1, bits), zero, zero, zero, I.point(x, bits), y,
             zero, zero, r1, r2, zero)
    system.validate_box(state)
    return system, state


def factors(box, negative):
    """A B = (|Y| +/- Yx) det(u^2,Y), with a fixed chart per release."""
    u, v, _, _, x, y = box[:6]
    r = (x.square() + y.square()).sqrt()
    h, k = (y, r - x) if negative else (r + x, y)
    require((k if negative else h).lo > 0 and r.lo > 0, "Unresolved half-angle chart")
    return (u * h + v * k, u * k - v * h), r, h, k


def monotone(system, box, negative):
    u, v, w, z, x, y, p, q = box[:8]
    _, r, h, k = factors(box, negative)
    rho = u.square() + v.square()
    X, Y = u.square() - v.square(), 2 * u * v
    for share in (system.beta, -system.alpha):
        length2 = (x + share * X).square() + (y + share * Y).square()
        require(length2.lo > 0, "A third-body distance could vanish")
    du = w / (4 * system.mu)
    dv = z / (4 * system.mu)
    dx = rho * p / system.nu
    dy = rho * q / system.nu
    dr = (x * dx + y * dy) * r.reciprocal()
    dh, dk = (dy, dr - dx) if negative else (dr + dx, dy)
    dA = du * h + u * dh + dv * k + v * dk
    dB = du * k + u * dk - dv * h - v * dh
    return dA.hi < 0 and dB.hi < 0


def bracket(step, rounds, negative):
    """Both factors have negative derivative. Isolate the earlier zero."""
    lo, hi = F(0), F(1)
    for _ in range(rounds):
        mid = (lo + hi) / 2
        pair = factors(step.box(mid, mid), negative)[0]
        if all(z.lo > 0 for z in pair):
            lo = mid
        elif any(z.hi < 0 for z in pair):
            hi = mid
        else:
            break
    left = factors(step.box(lo, lo), negative)[0]
    right = factors(step.box(hi, hi), negative)[0]
    require(all(z.lo > 0 for z in left) and any(z.hi < 0 for z in right),
            "The sign change is unresolved")
    hit = step.box(lo, hi)
    a, b = factors(hit, negative)[0]
    # A surviving strictly positive factor rules out a simultaneous zero.
    if a.lo > 0 and right[1].hi < 0:
        side = 1
    elif b.lo > 0 and right[0].hi < 0:
        side = -1
    else:
        raise UnverifiedStep("Cannot separate an ordinary lineup from a binary")
    return side, hit


def solve(masses, e, c, gravity=1, *, width=F(1, 16), order=32, bits=208, budget=256):
    e, c, width = map(_rational, (e, c, width))
    if width <= 0 or bits < 96 or order < 10:
        raise ValueError("Use a positive step, at least 96 bits and order at least 10")
    negative = c < 0
    system, state = start(masses, e, c, gravity, bits)
    nodes, outputs = _field_graph(system)
    # The polynomial backend takes dyadic coefficient intervals.
    # Round a rational scale outwards once, keeping every edge index.
    nodes = tuple(
        ("scale", node[1], I.point(node[2], bits)) if node[0] == "rational_scale" else node
        for node in nodes
    )
    for attempt in range(1, budget + 1):
        try:
            (step,) = integrate_graph(
                nodes, outputs, state, width, 1, order, pieces=2, guard_bits=40
            )
            box = step.box()
            shrinking = monotone(system, box, negative)
            whole = factors(box, negative)[0]
            last = factors(step.endpoint(), negative)[0]
        except UnverifiedStep:
            width /= 2
            continue
        first = factors(step.box(0, 0), negative)[0]
        require(all(z.lo > 0 for z in first), "Unresolved start of a cell")
        if all(z.lo > 0 for z in whole) or (shrinking and all(z.lo > 0 for z in last)):
            state = step.endpoint()
            continue
        if shrinking and any(z.hi < 0 for z in last):
            side, hit = bracket(step, bits // 2, negative)
            gap = hit[0].square() + hit[1].square()
            require(gap.lo > 0 and hit[-1].lo > 0, "Unresolved gap or time")
            return Hit(side, gap, hit[-1], attempt)
        width /= 2
    raise UnverifiedStep("No separated first alignment within the step budget")


def compare():
    """Independently integrate the ordinary Gram-matrix equations."""
    from src.brake_map import first_contact
    from verify_close_pair import overlap

    e = F(1, 3)
    trials = (
        ((1, 2, 5), F(3, 5)),
        ((1, 2, 5), F(-3, 5)),
        ((3, 5, 4), F(-4, 5)),
        ((1, 2, 5), F(0)),
        ((1, 2, 5), F(-1, 18)),
    )
    for masses, c in trials:
        hit = solve(masses, e, c)
        l, m, _ = masses
        b = F(m, l + m)
        gram = (1, b + c / e, 1 / e**2 + b**2 + 2*b*c / e)
        ref = first_contact(
            gram, masses, bits=320, order=50, max_steps=650, rounds=105, defect_bits=155
        )
        # The second Gram entry is the dot product of the two edges.
        # Subtract b times the squared inner gap to refer to the pair center.
        sign = ref.gram[1] - b * ref.gram[0]
        require((sign * hit.side).lo > 0, "The two equations disagree on the side")
        for actual, other in ((hit.time, ref.time), (hit.gap, ref.gram[0].sqrt())):
            require(max(actual.width, other.width) < F(1, 10**20), "Wide independent enclosure")
            require(overlap(actual, other), "The two equations disagree")
    print("Five first alignments agree with the ordinary equations in time, gap and side.")


def inside(x, target, error):
    return target - error < x.lower and x.upper < target + error


def asymptotic(masses, e, c, hit):
    """Scaled signed-root and timing residuals. All endpoints are outward."""
    l, m, n = masses
    s, bits = l + m, hit.gap.bits
    k = pi(bits) * F(15 * n, 16 * s)
    asym = F(m - l, s)
    factor = c + e * F(7, 16) * asym * (1 - 5 * c**2)
    amplitude = k * I.point((1 + abs(c)) / F(2), bits).sqrt()
    signed = hit.side * hit.gap.sqrt() / e**3
    gap_error = (signed - amplitude * factor) / e
    relative_time = 2 * hit.time * I.point(2 * s, bits).sqrt() * pi(bits).reciprocal()
    time_error = (relative_time - 1) / e**3 - F(11 * n, 32 * s) * (3 * c**2 - 1)
    return gap_error, time_error


def compare_starts():
    from verify_close_pair import decimal_box, overlap

    print("Inner masses, distant mass, e, perpendicular gap / equal-arm gap")
    for masses in ((1, 2, 5), (3, 5, 4), (13, 2, 7)):
        l, m, n = masses
        sign = 1 if m > l else -1
        previous = F(0)
        for den in (4, 16, 64, 256, 1024, 4096):
            e = F(1, den)
            c = e * F(l - m, 2 * (l + m))
            p = solve(masses, e, 0)
            q = solve(masses, e, c)
            require(p.side == sign and q.side == -sign, "Unexpected middle body")
            ratio = p.gap * q.gap.reciprocal()
            require(ratio.width < F(1, 10**11), "Wide ratio enclosure")
            require(previous < ratio.lower <= ratio.upper < 49, "Ratio regression")
            previous = ratio.upper
            print(masses, e, decimal_box(ratio, 9))
            if den == 4:
                print("  gap 0", decimal_box(p.gap, 16))
                print("  gap", c, decimal_box(q.gap, 16))
            if den == 4096:
                for angle, ref in ((0, p), (c, q)):
                    repeat = solve(masses, e, angle, width=F(1, 32), order=36, bits=256)
                    require(ref.side == repeat.side and overlap(ref.time, repeat.time)
                            and overlap(ref.gap, repeat.gap), "Refinement disagrees")
                    print("  gap", angle, decimal_box(repeat.gap, 40))
                require(49 - ratio.lower < F(1, 200), "Pair of gaps too far from 49")
    print("Eighteen matched pairs, six refinements.")


def check_angles():
    from verify_close_pair import overlap

    masses = (1, 2, 5)
    for den in (256, 1024):
        e = F(1, den)
        for c in (1 - e**4, F(3, 5), F(1, 3), 0, F(-1, 3), F(-3, 5), -1 + e**4):
            hit = solve(masses, e, c, bits=256, order=36)
            x, t = asymptotic(masses, e, c, hit)
            require(inside(x, 0, 16 * e) and inside(t, 0, 12 * e),
                    "Angular expansion check failed")
            if c:
                require(hit.side * c > 0, "Orientation regression")
            if abs(c) == F(3, 5):
                reflected = solve((2, 1, 5), e, -c, gravity=9, bits=256, order=36)
                require(hit.side == -reflected.side and overlap(hit.gap, reflected.gap)
                        and overlap(hit.time, 3 * reflected.time), "Relabeling disagrees")
    print("Fourteen angle checks and four combined reflection and gravity checks.")


def cubic_checks():
    """Resolve two very small misses at exact rational starting cosines."""
    from verify_close_pair import decimal_box, overlap

    def aim(masses, e, factor):
        l, m, n = masses
        asym = F(m - l, l + m)
        bend = 7 * asym * (6 - asym**2) / 4096
        return -7 * asym * e / 16 + factor * bend * e**3

    print("Masses, distance, linear gap, cubic gap, linear gap relative to its limit")
    for masses in ((1, 2, 5), (8, 1, 4), (23, 22, 3)):
        l, m, n = masses
        sign = 1 if m > l else -1
        asym = F(m - l, l + m)
        bend = 7 * asym * (6 - asym**2) / 4096
        predicted = (pi(320) * F(15 * n, 16 * (l + m)) * bend).square() / 2
        for den in (4, 16, 64, 256, 1024, 4096):
            e = F(1, den)
            hits = [solve(masses, e, aim(masses, e, w), order=44, bits=320)
                    for w in (0, 1)]
            for hit in hits:
                require(hit.gap.width < hit.gap.lower / 10**14, "Wide tiny-gap enclosure")
            ratio = (hits[0].gap / e**12) * predicted.reciprocal()
            print(masses, den, decimal_box(hits[0].gap, 66), decimal_box(hits[1].gap, 66),
                  decimal_box(ratio, 7))
            # At four units a leading term alone can even give the wrong side.
            if den == 4 and masses == (1, 2, 5):
                require(hits[0].side == sign and hits[1].gap.lower > hits[0].gap.upper,
                        "Expected the finite-distance countercheck")
            if den >= 16:
                require(hits[0].side == -sign and hits[1].side == sign,
                        "Unexpected middle body at one of the two aims")
                require(hits[1].gap.upper < hits[0].gap.lower, "Cubic gap did not shrink")
            if den == 4096:
                require(inside(ratio, F(1), F(1, 200)), "Linear aim disagrees with limit")
                for w, ref in enumerate(hits):
                    fine = solve(masses, e, aim(masses, e, w), order=50, bits=384,
                                 width=F(1, 32))
                    require(fine.side == ref.side and overlap(ref.time, fine.time)
                            and overlap(ref.gap, fine.gap), "Cubic refinement disagrees")
                for step in (-1, 1):
                    probe = solve(masses, e, aim(masses, e, 1 + F(step, 100)),
                                  order=44, bits=320)
                    require(probe.side == sign * step, "One-percent offsets do not switch")
    print("Eighteen pairs of aims, six refinements and six one-percent offsets.")


def main():
    compare_starts()
    check_angles()
    cubic_checks()
    compare()
    try:
        solve((1, 1, 5), F(1, 64), 0)
    except UnverifiedStep as exc:
        require("simultaneous" in str(exc) or "binary" in str(exc),
                "Unexpected failure in the symmetric case")
        print("Symmetric simultaneous zero correctly left unresolved.")
    else:
        raise AssertionError("An equal-mass symmetric release needs a separate collision test")


if __name__ == "__main__":
    main()
