"""Exact visit-probability checks and an independent Cartesian ODE control.

Run with python3 checks/research/verify_observation_clock.py. Only display
formatting uses floating point. The direct integrator covers the start
of the motion. Analytic inequalities cover the full observation horizon.
"""

import sys
from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from src import global_taylor as gt
from src import observation_clock as oc
from src.planar_regularized import _Graph
from src.validated_three_body import Interval as I
from src.validated_three_body import UnverifiedStep

PRIMES = (3, 5, 7, 11, 13)
CLAUSES = ((1, -2, 3), (-1, 4), (2, 5), (-3, 4, -5), (-4, 1, 5), (-1, -2, -3))
M = prod(PRIMES)


def require_rejection(func, *args):
    try:
        func(*args)
    except (ValueError, UnverifiedStep, TypeError):
        return
    raise AssertionError("Negative control accepted")


def direct(clauses, primes):
    return {
        row
        for row in product((0, 1), repeat=len(primes))
        if all(any(row[abs(i) - 1] == int(i > 0) for i in clause) for clause in clauses)
    }


def check_count(clauses, primes=PRIMES, bits=192, inner=1, detail=False):
    c = oc.certify(oc.launch(prod(primes), bits=bits, inner=inner))
    probes = oc.observation_times(c.box, oc.encode(primes, clauses))
    target = oc.readings(c, probes)
    cert = oc.avoid(c, target)
    result, lower, upper = cert.decode(80)
    assert 0 <= lower <= cert.lower <= cert.upper <= upper <= 1
    rows = direct(clauses, primes)
    assert result == len(rows) == len(cert.pockets)
    assert {tuple(k % p for p in primes) for k in cert.pockets} == rows
    if detail:
        print("bits", bits, "masses", c.box.mass, "cycles", c.box.turns)
        print("times", len(probes), "phase tests", cert.tested, "allowed", cert.pockets)
        print(
            "lower upper", float(cert.lower), float(cert.upper), "dyadic", lower, upper
        )
        print(
            "angular error",
            float(c.angular_error),
            "position error",
            float(c.position_error),
            "minimum separation",
            float(c.min_gap),
        )
        print("assignments", result, "of", 1 << len(primes))
        assert result == 9 and cert.pockets == (
            1716,
            4005,
            4291,
            6930,
            8295,
            9010,
            10011,
            12376,
            13300,
        )
        assert len(probes) == 36 and cert.tested == 194677
        assert lower * 2**80 == 428125220 and upper * 2**80 == 428125221
        assert c.read_error < F(16, 10**56) and c.min_gap > F(27, 10**116)
        assert (
            F(35413688179009, 10**29)
            < cert.lower
            <= cert.upper
            < F(35413688179032, 10**29)
        )
        assert c.box.turns > 7 * 10**171
        # These are the schedule and error tolerances used by the Lean proof.
        assert c.box.turns == 15015 * ((2**192)**3 // (33 * 15015))
        assert c.read_error < F(1, 10**30)
        assert 2 * (c.box.pi.upper - c.box.pi.lower) * cert.sigma < F(1, 10**30)
        assert cert.lower == 18 * (cert.sigma - cert.sigma**2) / 15015
        assert cert.upper == 18 * (cert.sigma + cert.sigma**2) / 15015
        expected = {(p, r) for p in (3, 5, 7, 11, 13) for r in range(2, p)}
        expected.update(((33, 22), (65, 0), (105, 1), (105, 21), (429, 78), (1001, 638)))
        assert set(oc.encode(primes, clauses)) == expected
        assert cert.decode(56) == (9, F(25, 2**56), F(26, 2**56))
        for precision in range(1, 56):
            require_rejection(cert.decode, precision)
        print("Smallest resolving dyadic grid has 56 fractional bits")
        require_rejection(cert.decode, 40)
        require_rejection(oc.avoid, c, replace(target, weight=0))
        require_rejection(oc.avoid, c, oc.readings(c, probes[:1] + probes))
        require_rejection(oc.relative_position, c, F(7, 2), 0)
        require_rejection(oc.relative_position, c, 1, M)
        # At a node with center c=t_i only one term of Q survives.
        for i in (0, 1, len(probes) - 1):
            t = probes[i]
            r = target.radius2[i]
            assert target.target(t, r) == 0
            assert (target.target(t, 0) > 0) == (i == 0)
            assert (target.target(t, 1) < 0) == (i == 0)
        assert target.target(0, 0) > 0
        # An independent trigonometric readout at the centers of all
        # surviving pockets must avoid every target. Verify both phases
        # for a rejected index too.
        for k in cert.pockets + (0,):
            hits = 0
            for i, t in enumerate(probes):
                x, y = oc.relative_position(c, t, k)
                dist = (x - 1).square() + y.square()
                if i == 0:
                    assert dist.upper < target.radius2[i]
                elif dist.upper < target.radius2[i]:
                    hits += 1
                else:
                    assert dist.lower > target.radius2[i]
            assert bool(hits) == (k == 0)
        xx, yy = oc.relative_position(c, probes[0], F(1, 4))
        assert xx.contains(0) and yy.contains(1)
        assert max(xx.width, yy.width) < F(4, 10**55)
        print(
            "quarter-cycle displacement",
            float(xx.lower),
            float(xx.upper),
            float(yy.upper),
        )
    return result


def snapshot_check():
    for bits in (192, 224):
        for M0 in (3, 19, 137, 1 << 64):
            clock = oc.certify(oc.launch(M0, bits=bits))
            L, H = oc.snapshot(clock)
            exact = F(1, 4) - F(15, 1024 * M0 * M0)
            assert L < exact < H < F(1, 4) and H - L < F(2, 10**54)
            if M0 < 1000:

                def primitive(t, periods=M0):
                    z = (t + F(1, 2)) / periods
                    return (3 * z + z**3) / 4

                assert exact == sum(
                    primitive(i + F(1, 8)) - primitive(i - F(1, 8)) for i in range(M0)
                )
            else:
                print(
                    "snapshot",
                    bits,
                    "spread",
                    M0,
                    "width",
                    float(H - L),
                    "difference from quarter",
                    float(F(1, 4) - H),
                )


def singular_weight_check():
    intervals = []
    for spread, bits, n in (
        (1, 192, 104),
        (8, 192, 120),
        (32, 192, 158),
        (1 << 64, 192, 224),
        (1 << 64, 192, 248),
        (1 << 64, 224, 240),
    ):
        c = oc.certify(oc.launch(spread, bits=bits))
        lo, hi = oc.endpoint_weight(c, n)
        if spread <= 32:

            def root(j, den=8 * spread):
                return I.point(F(j, den), 350).sqrt()

            direct_sum = sum(root(8 * k + 5) - root(8 * k + 3) for k in range(spread))
            assert lo < direct_sum.lower <= direct_sum.upper < hi
        else:
            assert hi - lo < F(55, 10**46)
            assert (
                F("0.24999999998275944172759433479910815640879637")
                < lo
                < hi
                < F("0.24999999998275944172759433479910815640879639")
            )
            intervals.append((lo, hi))
            print("endpoint weight", bits, n, "width", float(hi - lo))
    assert max(l for l, h in intervals) < min(h for l, h in intervals)
    require_rejection(oc.endpoint_weight, oc.certify(oc.launch(7)))


def physical_prefix(bits, order, per_unit):
    # Independent physical check. Use three Newton accelerations, with
    # unit inner distance and speed. Keep the outer position divided by D
    # in the relative gaps to avoid products of very large variables.
    box = oc.launch(M, bits=bits)
    c = oc.certify(box)
    k = F(3433, 2)
    point = [(a + b) / 2 for a, b in zip(box.low, box.high)]
    point[-1] = box.high[-1] - box.scale * (k + F(1, 2)) / (3 * box.turns)
    # two vector gaps: x=q2-q1 divided by length, z=q0-q1 in
    # physical length, and their two velocity differences in speed units
    D = 1 / box.length
    prec = 400

    def pt(q):
        return I.point(q, prec)

    def diff(i, j, c):
        return tuple(pt(c * (point[i + h] - point[j + h])) for h in (0, 1))

    x = diff(4, 2, D)
    z = diff(0, 2, 1)
    r = diff(10, 8, F(1, box.scale))
    v = diff(6, 8, F(1, box.scale))

    def inv(a):
        return sum(t.square() for t in a).sqrt().reciprocal()

    column = tuple(z[j] - x[j] * box.length for j in (0, 1))
    init = x + z + r + v + (inv(x), inv(z), inv(column))
    a, b = box.mass[1:]
    g = _Graph(prec)
    U = tuple(g.node("input", i) for i in range(11))
    x, z, r, v = U[:2], U[2:4], U[4:6], U[6:8]
    C = (U[8], U[9], U[10])

    def drop(x, y):
        return tuple(i - j for i, j in zip(x, y))

    def scale(x, q):
        return tuple(i * q for i in x)

    def add(x, y):
        return tuple(i + j for i, j in zip(x, y))

    def dot(x, y):
        return sum(i * j for i, j in zip(x, y))

    d = box.length
    gaps = (x, z, drop(z, scale(x, d)))
    velocities = (r, scale(v, d), scale(drop(v, r), d))
    d3 = tuple(e * e * e for e in C)
    radial = tuple(-h * dot(w, p) for w, p, h in zip(gaps, velocities, d3))
    # Average acceleration of neither pair is used. Apply the six
    # Newton forces before taking acceleration differences.
    i, j, l = (
        scale(w, h * factor)
        for w, h, factor in zip(gaps, d3, (F(1, 11), d * d / 11, d * d / 11))
    )
    a0 = add(scale(j, -a), scale(l, -b))
    a1 = add(scale(i, b), j)
    a2 = drop(l, scale(i, a))
    rhs = r + scale(v, d) + drop(a2, a1) + drop(a0, a1) + radial
    grid = gt.integrate_graph(
        tuple(g.nodes),
        tuple(z.index for z in rhs),
        init,
        F(1, per_unit),
        16 * per_unit,
        order,
        pieces=1,
        guard_bits=22,
        signed_order=12,
        block=12,
    )
    maximum = 0
    for j in range(1, 17):
        state = grid[j * per_unit - 1].endpoint()
        expected = oc.relative_position(c, F(j) / box.rate, k)
        for u, w in zip(state[:2], expected):
            assert w.lower <= u.lower <= u.upper <= w.upper, (
                bits,
                j,
                float(u.lower),
                float(w.lower),
                float(w.upper),
            )
            maximum = max(maximum, u.width)
    print("Cartesian prefix", bits, len(grid), "cells; maximum width", float(maximum))
    return state


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print("Three-body observation clock. Uniform interval checks.", flush=True)
    check_count(CLAUSES, detail=True)
    assert check_count((), inner=2) == 32
    assert check_count(((1,), (-1,)), inner=2) == 0
    assert check_count(tuple((k,) for k in range(1, 6)), bits=208) == 1
    assert check_count(CLAUSES + ((1, -1), (2, 2, -2)), bits=208) == 9
    # Exhaust all signs of a three-variable clause and all subsets of
    # three further literals.
    n = 0
    for signs in product((-1, 1), repeat=3):
        clause = tuple(k * j for k, j in enumerate(signs, 1))
        for mask in range(8):
            extra = tuple((i + 1,) for i in range(3) if mask >> i & 1)
            check_count((clause,) + extra, (3, 5, 7), bits=112)
            n += 1
    print(n, "formula controls and five main cases passed.", flush=True)
    require_rejection(oc.encode, (3, 9), ())
    require_rejection(oc.certify, oc.launch(105, bits=10))
    box = oc.launch(M)
    low = list(box.low)
    low[7] = -box.scale
    require_rejection(oc.certify, replace(box, low=tuple(low)))
    low = list(box.low)
    low[-1] -= 1
    require_rejection(oc.certify, replace(box, low=tuple(low)))
    snapshot_check()
    singular_weight_check()
    for k in (20, 192):
        coarse = physical_prefix(k, 70, 8)
        fine = physical_prefix(k, 80, 10)
        for q, v in zip(coarse, fine):
            assert q.lower <= v.upper and v.lower <= q.upper
    print("All probability, clock, integration and rejection tests passed.")


if __name__ == "__main__":
    main()
