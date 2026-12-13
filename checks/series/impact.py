"""Check the ordinary inputs and the physical answer at an exact binary.

Rebuild 26 series by differentiating a scalar Hamiltonian in rational
series arithmetic. Obtain ordinary velocities as dq/du divided by dt/du,
independently of the three canonical momenta used to print the input.
"""

import sys
from functools import lru_cache
from pathlib import Path

from cases import binary
from equations import I, add, dot, hopf, parts, require, scale, sub
from flint import arb as R
from flint import ctx, fmpz
from flint import fmpq as Q
from recurrence import convolution, horner


def rat(word):
    a, _, b = word.partition("/")
    return Q(fmpz(a), fmpz(b or "1"))


@lru_cache(None)
def direct(i, n):
    return convolution(binary(i), n - 1)


def centered(M, edge):
    # Trial placement is (0, q2-q1, q3-q1).
    x = ((0, 0, 0), edge[0], scale(-1, edge[2]))
    cm = scale(1 / sum(M.m), add(*(scale(m, z) for m, z in zip(M.m, x, strict=True))))
    return tuple(sub(z, cm) for z in x)


def reference(i, u, k):
    M = binary(i).system
    a = abs(u)
    require(
        0 < a <= Q(1, 257),
        "this high-precision reference is for the near-contact offset",
    )
    # Position, physical-time derivative and near-binary velocity require
    # different amounts of working precision.
    # For these offsets dt/du is tiny. Retain guard digits for both divisions.
    n = 1 + (k + 183) // 8
    rows = direct(i, n)
    e = 3 * a**n / (1 - a)
    de = 3 * a ** (n - 1) * (n - (n - 1) * a) / (1 - a) ** 2
    value = tuple(R(p) + R(0, R(e)) for p in horner(rows, u))
    deriv = tuple(
        R(p) + R(0, R(de))
        for p in horner(tuple(scale(j, row) for j, row in enumerate(rows) if j), u)
    )
    U, _, tm, h = parts(value)
    A, _, dt, dh = parts(deriv)
    require(h > 0, "height")
    t = tm / h
    dt = (dt * h - tm * dh) / (h * h)
    require(dt > 0, "clock stall at ordinary offset")
    U0 = tuple(scale(1 / h, w) for w in U)
    U1 = tuple(scale(1 / h, sub(a, scale(dh, w))) for a, w in zip(A, U0, strict=True))
    edges = tuple(hopf(w) for w in U0)
    speeds = tuple(
        scale(1 / (2 * dt), sub(hopf(add(x, v)), hopf(sub(x, v))))
        for x, v in zip(U0, U1, strict=True)
    )
    return centered(M, edges), centered(M, speeds), -t


def impact(i):
    ex = binary(i)
    u, _, _, h = parts(ex.initial)
    return centered(ex.system, tuple(hopf(scale(1 / h, w)) for w in u))


def triples(it):
    out = tuple(tuple(map(rat, next(it).split())) for _ in I)
    require(all(len(row) == 3 for row in out), "malformed triple")
    return out


def box(rows, e):
    return tuple(tuple(R(x) + R(0, R(e)) for x in row) for row in rows)


def invariants(i, x, v, e):
    m = binary(i).system
    X, V = box(x, e), box(v, e)

    def norm(z):
        return dot(z, z).sqrt()

    d = [norm(sub(X[(k + 1) % 3], X[k])) for k in I]
    require(all(z > 0 for z in d), "ordinary data")
    require(
        d[i] < R("1e-18") and all(d[j] > 1 for j in I if i != j), "wrong close pair"
    )
    for w in (X, V):
        require(
            all(q.contains(0) for q in add(*(scale(m.m[j], w[j]) for j in I))), "center"
        )
    energy = sum(m.m[j] * dot(V[j], V[j]) / 2 - m.c[j] / d[j] for j in I)
    require(energy.contains(m.e), "energy")
    angular = sum(m.m[j] * (X[j][2] * V[j][0] - X[j][0] * V[j][2]) for j in I)
    require(angular.contains(Q(1, 2)) and angular > R("0.49"), "spin")
    return d[i]


def audit(path, require_answers=False, require_resolved=False):
    it = iter(path.read_text().splitlines())
    seen = set()
    contacts = 0
    controls = 0
    for header in it:
        mark, idx, uq, nk, tq = header.split()
        i, u, k, t = int(idx), rat(uq), int(nk), rat(tq)
        require(mark == "data" and i in I and (i, u) not in seen, "bad case header")
        seen.add((i, u))
        x, v = triples(it), triples(it)
        e = Q(1, 2**k)
        gap = invariants(i, x, v, e)
        X, V, T = reference(i, u, k)
        require(T * u < 0 and abs(T - t) < R(e), "clock sign or value")
        require(abs(T + t) > R(e), "inverted time not rejected")
        controls += 1
        for rows, values in [(x, X), (v, V)]:
            for j in I:
                for a, b in zip(rows[j], values[j], strict=True):
                    require(abs(b - a) < R(e), "outside printed coordinate budget")
                    require(abs(b - a - 3 * e) > R(e), "3-unit corruption not detected")
                    controls += 1
        trial = next(it).split()
        info = "names only"
        if trial in (["limit"], ["data-only"]):
            info = trial[0]
            require(not require_answers, "solver stopped early")
        else:
            tag, tol, order, bits, left, right = trial
            tol = rat(tol)
            require(
                tag == "hit" and tol > 0 and int(order) > 0 and int(bits) > 0,
                "malformed result",
            )
            require(-1 < rat(left) < rat(right) < 1, "bad bracket")
            require(t * rat(left) > 0 and t * rat(right) > 0, "invalid time direction")
            w = triples(it)
            y = impact(i)
            err = max(dot(d, d) for d in (sub(w[j], y[j]) for j in I))
            require(err < tol**2, "contact position mismatch")
            for j in I:
                require(abs(w[j][2] - y[j][2] + 3 * tol) > tol, "position mutation")
                controls += 1
            if require_resolved:
                require(gap > 4 * tol, "accuracy cannot resolve the incoming gap")
                require(
                    max(dot(z, z) for z in (sub(w[j], x[j]) for j in I)) > tol**2,
                    "output within tolerance of the start",
                )
            contacts += 1
            info = f"N={order} bits={bits} err<={R(err).sqrt().str(6)}"
        print(
            "PASS",
            i,
            "u",
            u,
            "time",
            T.str(8),
            "initial separation",
            gap.str(8),
            info,
            flush=True,
        )
    if "--all" in sys.argv:
        require(
            seen == {(i, Q(s, 257)) for i in I for s in [-1, 1]}, "incomplete case set"
        )
    require(bool(seen), "empty file")
    print(
        "PASS",
        len(seen),
        "ordinary starts,",
        len(seen) * 19,
        "input scalars,",
        contacts,
        "impact outputs,",
        controls,
        "negative controls",
        flush=True,
    )


if __name__ == "__main__":
    ctx.prec = 768
    for file in (q for q in sys.argv[1:] if not q.startswith("--")):
        audit(Path(file), "--hits" in sys.argv, "--resolve" in sys.argv)
