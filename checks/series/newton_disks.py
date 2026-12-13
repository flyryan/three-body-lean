"""Enclose a proposed path using its position polynomials alone.

The recomputation does not read the proposed force polynomials, errors or
clearance. Cauchy's estimate bounds tails of inverse-cube accelerations
on complex disks. For real times a twice-integrated residual bound gives
a new position and velocity tolerance at every join.
"""

import argparse
from ast import literal_eval
from dataclasses import dataclass
from functools import reduce
from math import ceil, log2
from pathlib import Path

from flint import arb as R
from flint import arb_poly as P
from flint import arb_series as S
from flint import ctx
from flint import fmpq as Q

M = (3, 4, 5)
I = range(3)
PAIRS = ((0, 1), (1, 2), (0, 2))
X0 = (1, 3, 0, -2, -1, 0, 1, -1, 0)
V0 = (Q(1, 10**6), 0, Q(1, 1000), -Q(3, 4 * 10**6), 0, -Q(1, 500), 0, 0, Q(1, 1000))


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def maximum(seq):
    x = reduce(R.max, seq)
    require(x.is_finite(), "non-finite upper bound")
    return x.upper()


def minimum(seq):
    x = reduce(R.min, seq)
    require(x.is_finite(), "non-finite lower bound")
    return x.lower()


def dist(u, v):
    # Upper bound, including a component whose ball contains zero.
    s = sum((a - b).abs_upper() ** 2 for a, b in zip(u, v, strict=True))
    return s.upper().sqrt().upper()


def mismatch(u, v):
    return maximum(dist(u[3 * i : 3 * i + 3], v[3 * i : 3 * i + 3]) for i in I)


def parse(name):
    with Path(name).open() as lines:
        for header in lines:
            k, h, _, _, _ = header.split()
            scale = 2 ** int(k)
            h = Q(h)
            require(h > 0, "step length")
            components = []
            for _ in range(9):
                row = list(map(int, next(lines).split()))
                components.append(P([R(x) / scale for x in row]))
            for _ in I:
                next(lines)
            yield h, components


def majorant(z):
    return P([a.abs_upper() for a in z.coeffs()])


def disk(gaps):
    """On |s|<=r require Re(sum_j gap_j(s)^2)>0 for every pair."""
    polys = {}
    bounds = {}
    for pair, gap in gaps.items():
        z = sum(a * a for a in gap)
        polys[pair] = z
        bounds[pair] = (2 * z[0], majorant(z), sum(majorant(a) for a in gap))
    for r in (8, 6, 5, 4, 3, 2, Q(3, 2)):
        lo = {pair: (b - c(r)).lower() for pair, (b, c, _) in bounds.items()}
        if all(l > 0 for l in lo.values()):
            # Cauchy estimate for the sum of absolute component errors.
            big = maximum(bounds[pair][2](r) / l.sqrt() ** 3 for pair, l in lo.items())
            sep = {
                pair: (b - c(1)).sqrt().lower() for pair, (b, c, _) in bounds.items()
            }
            return r, polys, big, sep
    raise ArithmeticError("no disk")


def residual(h, p, M=M):
    gaps = {(i, j): [p[3 * j + a] - p[3 * i + a] for a in I] for i, j in PAIRS}
    r, polys, big, sep = disk(gaps)
    # This logarithm only chooses a proposed truncation order. The
    # actual tail bound below uses that order and interval powers.
    n = max(
        1 + max(a.degree() for a in p), 1 + ceil((ctx.prec - 74) / log2(float(R(r))))
    )
    require(ctx.cap >= n, "insufficient series cap")
    # Taylor coefficients through order n-1, recomputed from position.
    a = [S([0], prec=n) for _ in range(9)]
    for (i, j), gap in gaps.items():
        inv = S(polys[i, j].coeffs(), prec=n).rsqrt()
        multiplier = inv * inv * inv
        for u, g in enumerate(gap):
            b = S(g.coeffs(), prec=n) * multiplier
            a[3 * i + u] += M[j] * b
            a[3 * j + u] -= M[i] * b
    require(all(x.prec >= n for x in a), "truncated expansion")

    def discrepancy(u):
        poly = p[u].derivative().derivative() - P(a[u].coeffs()) * (h * h)
        return sum(b.abs_upper() for b in poly.coeffs())

    defect = maximum(sum(discrepancy(3 * i + j) for j in I) for i in I)
    tail = h * h * sum(M) * big / (R(r) ** (n - 1) * (r - 1))
    # Hold back one part in 2^24 of each separation for real errors.
    safe = {ij: z * (1 - R(2) ** (-24)) for ij, z in sep.items()}
    lip = [R(0) for i in I]
    for (i, j), d in safe.items():
        c = h * h * 4 / d**3
        lip[i] += c * M[j]
        lip[j] += c * M[i]
    return (defect + tail).upper(), maximum(lip), minimum(safe.values()), r


@dataclass
class Step:
    start: Q
    length: Q
    p: list
    v: list
    dq: R
    dv: R
    distance: R


def bound(file, stop=12, *, path=None, masses=M, position=X0, velocity=V0):
    oldq = list(map(R, position))
    oldv = list(map(R, velocity))
    eq = ev = R(0)
    t = Q(0)
    for length, p in parse(file) if path is None else path:
        h = R(length)
        v = [z.derivative() * (1 / h) for z in p]
        ex = eq + mismatch(oldq, [z[0] for z in p])
        ey = ev + mismatch(oldv, [z[0] for z in v])
        u, l, d, _ = residual(h, p, masses)
        require(l < 2 and d > 0, "clearance")
        eq = (
            (ex + h * ey + u / 2) / (1 - l / 2) * (1 + R(2) ** (-48))
            + R(2) ** (64 - ctx.prec)
        ).upper()
        ev = (ey + (u + l * eq) / h).upper()
        require(
            ex + h * ey + (u + l * eq) / 2 < eq and 2 * eq < d * R(2) ** (-24),
            "position enclosure",
        )
        yield Step(t, length, p, v, eq, ev, d)
        oldq = [z(1) for z in p]
        oldv = [z(1) for z in v]
        t += length
    require(t == stop, "terminal time")


CUTOFF = Q(3, 5)
START = Q(0)
END = Q(1)


def evaluate(step, z):
    return (
        [f(z) + R(0, step.dq) for f in step.p],
        [f(z) + R(0, step.dv) for f in step.v],
    )


def dot(u, v):
    return sum(a * b for a, b in zip(u, v, strict=True))


def delta(x, i, j):
    return [x[3 * j + k] - x[3 * i + k] for k in I]


def acceleration(x, M=M):
    a = [R(0) for _ in range(9)]
    for i, j in PAIRS:
        g = delta(x, i, j)
        d = dot(g, g)
        if not d > 0:
            return None
        f = 1 / (d * d.sqrt())
        for k in I:
            a[3 * i + k] += M[j] * g[k] * f
            a[3 * j + k] -= M[i] * g[k] * f
    return a


def sign(x):
    require(x.is_finite(), "non-finite sign")
    if x > 0:
        return 1
    if x < 0:
        return -1
    return 0


def pair_data(step, pair, z):
    x, v = evaluate(step, z)
    u = delta(x, *pair)
    w = delta(v, *pair)
    return dot(u, u) - CUTOFF**2, dot(u, w), x, u, w


def isolate(step, pair, a, b, kind, slope, refinements=118):
    """A strictly monotone scalar on [a,b]. Test both endpoints."""

    def get(x, extra=False):
        r = sign(pair_data(step, pair, R(x))[kind])
        require(extra or r != 0, "uncertain endpoint or bisection value")
        return r

    sa, sb = get(a), get(b)
    if sa == sb:
        return
    require(sb == slope, "wrong derivative sign")
    for j in range(max(118, refinements)):
        c = (a + b) / 2
        sc = get(c, j >= 118)
        if not sc:
            break  # Keep the last pair of strictly opposite signs.
        if sc == sa:
            a = c
        else:
            b = c
    z = R(a).union(R(b))
    t = step.start + step.length * z
    v = pair_data(step, pair, z)[0]
    if kind == 0:
        label = "exit" if slope > 0 else "enter"
        require(v.is_finite() and 0 in v, "threshold bracket")
        d = R(CUTOFF)
    else:
        if v > 0:
            return
        require(v < 0, "uncertain distance at extremum")
        label = "min" if slope > 0 else "max"
        d = (v + CUTOFF**2).sqrt()
    yield t, pair, label, d


def events(step, pair, kind, a=START, b=END, depth=0, masses=M, refinements=118):
    z = R(a).union(R(b))
    y, g, x, u, w = pair_data(step, pair, z)
    if kind == 0:
        if sign(y):
            return
        slope = sign(g)
    else:
        if y > 0 or sign(g):
            return
        f = acceleration(x, masses)
        slope = 0 if f is None else sign(dot(w, w) + dot(u, delta(f, *pair)))
    if slope:
        yield from isolate(step, pair, a, b, kind, slope, refinements)
        return
    require(depth < 50, "could not separate threshold from stationary point")
    c = (a + b) / 2
    yield from events(step, pair, kind, a, c, depth + 1, masses, refinements)
    yield from events(step, pair, kind, c, b, depth + 1, masses, refinements)


def invariants(x, v, M=M):
    for s in [x, v]:
        for a in I:
            yield sum(m * s[3 * i + a] for i, m in enumerate(M))
    for a, b in PAIRS:
        yield sum(
            m * (x[3 * i + a] * v[3 * i + b] - x[3 * i + b] * v[3 * i + a])
            for i, m in enumerate(M)
        )
    e = (
        sum(m * sum(v[3 * i + a] * v[3 * i + a] for a in I) for i, m in enumerate(M))
        / 2
    )
    for i, j in PAIRS:
        g = delta(x, i, j)
        e -= M[i] * M[j] / dot(g, g).sqrt()
    yield e


# Endpoint precision and guaranteed minimum distance in the Lean program.
# The interval reconstruction itself never uses the proposed error radii.
LIMITS = {
    12: (7, Q(841, 100000), Q(6, 10**24), Q(4, 10**23)),
    24: (13, Q(1, 2500), Q(1, 10**24), Q(1, 10**23)),
    49: (27, Q(1, 2500), Q(1, 10**50), Q(1, 10**50)),
}


def confirm_summary(file, last, n, entries, stop):
    expected, gap, e_q, e_v = LIMITS[stop]
    rows = Path(file).read_text().splitlines()
    tag, count, t, eq, ev, total = rows[0].split()
    require(
        tag == "end" and int(count) == n and Q(t) == stop and int(total) == entries,
        "bad summary",
    )
    dq, dv = R(Q(eq)), R(Q(ev))
    require(dq > 0 and dv > 0 and dq < e_q and dv < e_v, "end error")
    tag2, sep, maxq, maxv = rows[1].split()
    require(
        tag2 == "global" and Q(sep) >= gap and Q(maxq) >= Q(eq) and Q(maxv) >= Q(ev),
        "summary limits",
    )
    require(
        len(rows) in (9 + expected, 9 + 2 * expected)
        or (stop == 12 and len(rows) == 8),
        "output length",
    )
    for k, (u, bound0) in enumerate([(last.p, dq), (last.v, dv)]):
        values = [R(Q(t)) for line in rows[2 + 3 * k : 5 + 3 * k] for t in line.split()]
        require(len(values) == 9, "output row length")
        # Compare each reported center to a new, much smaller enclosure.
        diff = mismatch([p(1) for p in u], values)
        require(
            diff + (last.dq if k == 0 else last.dv) < bound0,
            "terminal position or velocity",
        )
        for j in range(9):
            changed = list(values)
            changed[j] += 3 * bound0
            require(mismatch([p(1) for p in u], changed) > bound0, "terminal mutation")


def observe(file, reference, bits, stop=12, *, return_last=False):
    expected, gap_limit, e_q, e_v = LIMITS[stop]
    require(bits >= 576, "need at least 576 bits")
    ctx.prec = bits
    ctx.cap = 2 * bits
    found = []
    d = R(10)
    u = v = R(0)
    entries = n = 0
    constants = list(invariants(list(map(R, X0)), list(map(R, V0))))
    for n, step in enumerate(bound(file, stop), 1):
        d = d.min(step.distance)
        u = u.max(step.dq)
        v = v.max(step.dv)
        entries += step.p[0].length()
        for end in [0, 1]:
            a = evaluate(step, R(end))
            require(
                all(
                    (x - y).is_finite() and (x - y).contains(0)
                    for x, y in zip(invariants(*a), constants, strict=True)
                ),
                "conservation",
            )
        for pair in PAIRS:
            if step.start == 0 or step.start + step.length == stop:
                end = R(0 if step.start == 0 else 1)
                require(pair_data(step, pair, end)[0] > 0, "endpoint already close")
            found.extend(events(step, pair, 0))
            found.extend(events(step, pair, 1))
    require(n > 0, "no steps")
    require(
        d > gap_limit and u < e_q and v < e_v,
        "trajectory bounds",
    )
    print("ranges", d.str(10), u.str(10), v.str(10))
    confirm_summary(reference, step, n, entries, stop)
    found.sort(key=lambda row: row[0].lower())
    prev = R(0)
    require(len(found) == 3 * expected, "wrong event count")
    for j in range(expected):
        group = found[3 * j : 3 * j + 3]
        require(
            [z[2] for z in group] == ["enter", "min", "exit"],
            "overlap or missing visit",
        )
        require(group[0][1] == group[1][1] == group[2][1], "changed pair during visit")
    for t, (i, j), label, gap in found:
        require(prev < t < stop, "unresolved ordering")
        print(label, f"{i + 1}{j + 1}", t.str(39), gap.str(39))
        prev = t
    print(
        "PASS",
        n,
        "steps",
        2 * n * len(constants),
        "conservation tests",
        len(found),
        "events, 18 negative checks",
    )
    return (found, step) if return_last else found


def match_output(row, x):
    head, tail, radius, micro, a, b = row
    center = (head + sum(Q(c, 2**n) for n, c in enumerate(tail, 1))) / Q(2**96)
    allowed = Q(radius, 2**96)
    require(abs(x - center) < allowed, "response polynomial")
    require(abs(x - Q(micro, 10**6)) < Q(1, 2 * 10**6), "decimal rounding")
    for bits, l, u in [a, b]:
        require(x > Q(l, 2**bits) and x < Q(u, 2**bits), "reference box")
    return (abs(x - center) / allowed).upper()


def match_all(found):
    table = Path(__file__).resolve().parents[2] / "ThreeBody" / "SevenData.lean"
    blocks = table.read_text().split("def data :")[0].split(" : Row :=")[1:]
    require(len(blocks) == 7 and len(found) == 21, "event count")
    winners = []
    for j, part in enumerate(blocks):
        body = part.split("def ")[0].strip()
        pair, time, distance = literal_eval(body.replace("⟨", "(").replace("⟩", ")"))
        block = found[3 * j : 3 * j + 3]
        require([x[2] for x in block] == ["enter", "min", "exit"], "unexpected order")
        require(all(x[1] == pair for x in block), "pair labels")
        t, _, _, d = block[1]
        winners.extend([match_output(time, t), match_output(distance, d)])
    require(maximum(winners) < Q(127, 1000), "response error allowance")
    print("max fraction of stated radius", maximum(winners).str(8))
    print(
        "PASS 7 disjoint visits, 7 minima, 14 polynomial predictions, 28 recorded intervals"
    )


def check_reports(hits, lines):
    require(len(lines) == len(hits), "record count")
    for text, (t, (i, j), _, d) in zip(lines, hits, strict=True):
        word, pair, a, b, c, e = text.split()
        require(word == "pass" and pair == f"{i + 1}{j + 1}", "label mismatch")
        require(
            t > Q(a) and t < Q(b) and d > Q(c) and d < Q(e), "reported event bounds"
        )


def check_crossings(found, lines, stop):
    require(3 * len(lines) == len(found), "crossing count")
    total = R(0)
    lo = hi = Q(0)
    previous = Q(0)
    for j, line in enumerate(lines):
        tag, *fields = line.split()
        require(tag == "cross" and len(fields) == 4, "crossing fields")
        a, b, c, d = map(Q, fields)
        entry, turn, leave = found[3 * j : 3 * j + 3]
        require(
            previous < a < entry[0] < b < turn[0] < c < leave[0] < d < stop,
            "crossing times",
        )
        previous = d
        total += leave[0] - entry[0]
        lo += c - b
        hi += d - a
    require(lo < total < hi, "sum of durations")
    return total


def compare_crossings(found, lines, ports, stop):
    total = check_crossings(found, lines, stop)
    if ports is not None:
        proposal = ["cross " + s for s in Path(ports).read_text().splitlines()]
        require(proposal == lines, "crossing proposals differ")
    print(
        "PASS",
        2 * len(lines),
        "crossings, total time",
        total.str(37),
        "percentage",
        (100 * total / stop).str(37),
    )

    rejected = 0

    def reject(changed):
        nonlocal rejected
        try:
            check_crossings(found, changed, stop)
        except ArithmeticError:
            rejected += 1
            return
        raise ArithmeticError("accepted changed crossing")

    reject(lines[:-1])
    reject([*lines, lines[-1]])
    for j, line in enumerate(lines):
        _, a, b, c, d = line.split()
        for altered in [
            f"cross {b} {a} {c} {d}",
            f"cross {a} {b} {d} {c}",
            f"cross 0 {a} {c} {d}",
            f"cross {a} {b} {d} {stop}",
        ]:
            reject([*lines[:j], altered, *lines[j + 1 :]])
    print(f"PASS {rejected} altered crossing reports rejected")


def compare_encounters(found, reference, visits, stop, ports=None):
    extra = Path(reference).read_text().splitlines()[8:]
    if not extra:
        require(ports is None and visits is None and stop == 12, "missing event report")
        return
    hits = [z for z in found if z[2] == "min"]
    n = len(hits)
    require(extra[0] == f"counts {n} {n} threshold 3/5", "event and component counts")
    lines = extra[1 : 1 + n]
    crossings = extra[1 + n :]
    if crossings or ports is not None:
        compare_crossings(found, crossings, ports, stop)
    check_reports(hits, lines)
    print(f"PASS {n} reported times and {n} distances in their exact output intervals")
    winner = 4 if stop == 12 else 8
    require(
        all(j == winner or hits[winner][3] < z[3] for j, z in enumerate(hits)),
        "closest visit",
    )
    if visits is not None:
        first, cuts, *claims = Path(visits).read_text().splitlines()
        require(first == f"{n} {stop}", "proposed visits header")
        cuts = list(map(Q, cuts.split()))
        require(
            len(cuts) == n + 1 and cuts[0] == 0 and cuts[-1] == stop, "cut endpoints"
        )
        require(
            ["pass " + s for s in claims] == lines, "Lean and proposed intervals differ"
        )
        for j in range(n):
            require(
                cuts[j] < found[3 * j][0] and found[3 * j + 2][0] < cuts[j + 1],
                "cut within visit",
            )
        print(f"PASS {n + 1} separator times, all intervals matched the proposal")
    rejected = 0

    def reject(changed):
        nonlocal rejected
        try:
            check_reports(hits, changed)
        except ArithmeticError:
            rejected += 1
            return
        raise ArithmeticError("accepted changed report")

    reject(lines[1:])
    reject([*lines, lines[-1]])
    for j, line in enumerate(lines):
        _, p, a, b, c, e = line.split()
        for changed in [
            f"pass 12 {a} {b} {c} {e}",
            f"pass {p} {b} {a} {c} {e}",
            f"pass {p} {a} {b} {e} {c}",
        ]:
            reject([*lines[:j], changed, *lines[j + 1 :]])
    print(f"PASS {rejected} altered event reports rejected")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witness")
    parser.add_argument("report")
    parser.add_argument("--stop", type=int, default=12, choices=tuple(LIMITS))
    parser.add_argument(
        "--visits", help="exact list and separator times from newton_propose.py"
    )
    parser.add_argument("--ports", help="entry and exit bounds from newton_ports.py")
    parser.add_argument("--bits", type=int)
    args = parser.parse_args()
    precision = (
        args.bits if args.bits is not None else {12: 576, 24: 1152, 49: 1536}[args.stop]
    )
    found = observe(args.witness, args.report, precision, args.stop)
    match_all(found[:21])
    compare_encounters(found, args.report, args.visits, args.stop, args.ports)
