"""Check Cartesian to contact and beyond, for both orientations and all pairs."""

import argparse
from itertools import pairwise
from pathlib import Path

from defects import binary, certify, maxup, read
from equations import I, dot, require, sub
from flint import arb as R
from flint import ctx
from flint import fmpq as Q
from impact import impact, rat, triples


def dist(x, y):
    v = sub(x, y)
    return R(dot(v, v)).nonnegative_part().sqrt()


def stamp(b, k):
    num, den, err, herr = b
    require(err >= 0 and den > herr >= 0, "broken time enclosure")
    return (R(Q(num, 2**k)) + R(0, R(Q(err, 2**k)))) / (
        R(Q(den, 2**k)) + R(0, R(Q(herr, 2**k)))
    )


def check(path, full=False):
    lines = iter(Path(path).read_text().splitlines())
    tested = set()
    count = bad = terms = 0
    maxsmall, maxlarge = R(0), R(0)
    for line in lines:
        word, s, q, k, n, deg = line.split()
        i, k, n, deg = map(int, (s, k, n, deg))
        q = rat(q)
        require(i in I and abs(q) == Q(1, 257) and word == "start", "bad header")
        D = 1 if q < 0 else -1
        require((i, D) not in tested, "repeated path")
        tested.add((i, D))
        terms += 24 + n * deg
        ex = binary(i)
        seed = tuple(R(x) for x in ex.initial)
        a = certify(ex.system, seed, R(q).atanh() * ex.system.width, 20, True)
        t0 = a.stamp(R(1))
        require(t0 * D < 0, "start must precede the collision in the search direction")
        gx = read(ex.system, a.value(R(1)))
        require(all(dist(gx[j], gx[j - 1]) > 0 for j in I), "ordinary start")
        stops = []
        for j in range(n + 1):
            head, num, L, x, h, r, rh = next(lines).split()
            require(head == "step" and int(num) == j + 1, "step order")
            require(rat(L) == D * (Q(1, 1000000) if not j else Q(16)), "meter signs")
            T = stamp(tuple(map(int, (x, h, r, rh))), k)
            require(D * (T - (stops[-1] if stops else 0)) > 0, "step order or error")
            stops.append(T)
        require((t0 + stops[0]) * D > 0, "no strict crossing in first arc")
        phases = []
        final_gap = None
        used = set()
        arcs = []
        start = seed
        for rt in map(Q, (-1, 0, Q(1, 10**6), Q(1, 10**5), Q(1, 20000), Q(1, 10000))):
            head, r, eps, bits, l, h = next(lines).split()
            r, eps, l, h = map(rat, (r, eps, l, h))
            require(
                head == "answer"
                and rt == r
                and eps == Q(1, 10 ** (26 if r <= 0 else 12)),
                "wrong target",
            )
            require(0 <= l < h <= 1 and h - l == Q(1, 2 ** int(bits)), "bracket shape")
            y = triples(lines)
            T = t0 / 2 if r < 0 else R(D * rt)
            j = next(
                (u for u, last in enumerate(stops) if (t0 + last - T) * D > 0), None
            )
            require(
                j is not None and ((t0 + (stops[j - 1] if j else 0) - T) * D < 0),
                "ambiguous step",
            )
            used.add(j)
            if r == 0:
                x = impact(i)
                require(
                    all(
                        y[i][k] == y[(i + 1) % 3][k]
                        or abs(y[i][k] - y[(i + 1) % 3][k]) < 2 * eps
                        for k in I
                    ),
                    "binary not enclosed",
                )
            else:
                if r < 0:
                    arc = a
                else:
                    while not arcs or D * (arcs[-1].stamp(R(1)) - T) < 0:
                        require(len(arcs) < 10, "reference exceeded")
                        arc = certify(ex.system, start, Q(D * 12), 48, not arcs)
                        start = arc.value(R(1))
                        arcs.append(arc)
                    arc = arcs[-1]
                left, right = arc.bracket(T)
                x = read(ex.system, arc.value(left.union(right)))
                require(
                    all(dist(y[u], y[u - 1]) > 2 * eps for u in I), "separation check"
                )
                require(
                    all(dist(x[u], x[u - 1]) > 0 for u in I), "reference separation"
                )
                require(
                    any(dist(y[u], impact(i)[u]) > eps for u in I),
                    "stale impact accepted",
                )
                bad += 1
            err = maxup(dist(z, w) for z, w in zip(x, y, strict=True))
            require(err < R(eps), "physical position bound")
            for j in I:
                for k0 in I:
                    require(
                        abs(y[j][k0] + 3 * eps - x[j][k0]) > eps, "coordinate mutation"
                    )
                    bad += 1
            gap = dist(x[i], x[(i + 1) % 3])
            phases.append(gap)
            if r <= 0:
                maxsmall = max(maxsmall, err)
            else:
                maxlarge = max(maxlarge, err)
            count += 1
            final_gap = gap
        require(
            phases[1] == 0 and all(a < b for a, b in pairwise(phases[1:])),
            "missed crossing",
        )
        require(min(used) == 0 and max(used) >= 2, "no multiple-step crossing")
        print(
            f"pair {i} direction {D} start {t0.str(7)} windows {sorted(used)} stop {(t0 + stops[-1]).str(9)} final gap {final_gap.str(9)}",
            flush=True,
        )
    require(bool(tested), "empty run")
    if full:
        require(len(tested) == 6, "not all pairs and directions")
    print(
        "PASS",
        len(tested),
        "ordinary starts",
        count,
        "queries",
        9 * count,
        "position coordinates",
        bad,
        "negative checks",
        terms,
        "step vectors",
    )
    print("max errors near impact", maxsmall.str(9), "far side", maxlarge.str(9))


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("file")
    p.add_argument("--full", action="store_true")
    args = p.parse_args()
    ctx.prec = 440
    check(args.file, args.full)
