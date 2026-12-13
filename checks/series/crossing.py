"""Independent check of a multi-step crossing, in the original meter variable.

Use a single ordinary Taylor expansion at the exact contact, using
a fixed center and the original independent variable. The solver uses
moving centers and a change of variable.
Arb encloses all endpoint tests and the entire physical answer bracket.
"""

import sys
from functools import lru_cache
from itertools import pairwise
from pathlib import Path

from cases import binary
from equations import I, dot, field, gradient_field, hopf, parts, require, scale, sub
from flint import arb as R
from flint import arb_series as S
from flint import ctx
from flint import fmpq as Q
from impact import centered, impact, rat, triples
from recenter import BLOCKS, tight_terms
from recenter_ref import continuous_test
from recurrence import horner


@lru_cache(None)
def ordinary(i, n):
    ex = binary(i)
    require(continuous_test(ex)["collisions_in_open_interval"] == 1, "contact count")
    # If sum_{j<=n}|c_j|16^j <= B, triangular convolution and the field
    # multilinear budgets bound the corresponding sum through order n+1.
    # Hence on |t|<=2 the omitted series is bounded by B/8^n.
    B = Q(11, 10)
    require(1 + Q(16, 20480) * (12 * B**8 + 39 * B**10) <= B, "majorant")
    require(dot(ex.initial, ex.initial) == 1, "unit start")
    rows = [tuple(R(q) for q in ex.initial)]
    for m in range(n - 1):
        ctx.cap = m + 1
        rhs = field(ex.system, tuple(S(list(c)) for c in zip(*rows, strict=True)))
        require(all(a.prec > m for a in rhs), "order lost")
        rows.append(tuple(R(ex.system.width) * a[m] / (m + 1) for a in rhs))
    # A second check of the full truncated jet using Hamiltonian
    # differentiation rather than the recurrence's explicit formulas.
    ctx.cap = n - 1
    along = gradient_field(
        ex.system, tuple(S(list(c)) for c in zip(*rows, strict=True))
    )
    for r in range(26):
        require(along[r].prec >= n - 1, "short gradient series")
        for k in range(n - 1):
            code = rows[k + 1][r] * (k + 1)
            other = R(ex.system.width) * along[r][k]
            require((code - other).contains(0), "Hamiltonian gradient disagrees")
    return rows, B / 8**n


def value(i, t, n):
    require(abs(t) < 2, "outside compact check region")
    rows, tail = ordinary(i, n)
    return tuple(z + R(0, R(tail)) for z in horner(rows, t))


def positions(i, z):
    U, _, _, h = parts(z)
    require(h > 0, "height")
    return centered(binary(i).system, tuple(hopf(scale(1 / h, p)) for p in U))


def distance(z):
    return R(dot(z, z)).nonnegative_part().sqrt()


def check_center(v, y, d):
    for a, b in BLOCKS:
        e = distance(sub(y[a:b], v[a:b]))
        require(e < R(d), "center discrepancy")
        require(abs(v[a] + 3 * d - y[a]) > R(d), "corrupted center not detected")


def ops(n):
    return 496 * n * (n - 1) + 417 * (n - 1)


def audit(path):
    lines = iter(path.read_text().splitlines())
    paths = answers = 0
    for line in lines:
        word, i, rev, j, m, nodes, bits, tol, prep, total, nr, runs, calls = (
            line.split()
        )
        i, j, m, nodes, bits, prep, total, nr, runs, calls = map(
            int, (i, j, m, nodes, bits, prep, total, nr, runs, calls)
        )
        require(word == "path" and i in I and rev in ("true", "false"), "bad case")
        require(j == 2 and m == 2 * j, "need a two-step start and a four-step flight")
        d = -1 if rev == "true" else 1
        tol = rat(tol)
        N = tight_terms(bits, m + 1)
        K = tight_terms(N, j + 1)
        require((j * K, (m + 1) * N) == (prep, total), "charged coefficients")
        require(
            nr >= j and runs >= m + 1 and calls == nr * ops(K) + runs * ops(N),
            "operation ledger",
        )
        n = (bits + 90) // 3 + 1
        pitch = (R(1) / 2).atanh()
        stamps = []
        err = Q(1, 2**bits)
        for index in range(m + 1):
            z = tuple(map(rat, next(lines).split()))
            require(len(z) == 26, "center length")
            p = value(i, d * (index - j) * pitch, n)
            check_center(z, p, Q(1, 2**N) if index == 0 else err)
            x = positions(i, p)
            close = distance(sub(x[i], x[(i + 1) % 3]))
            if index != j:
                require(close > 4 * tol, "ordinary center not resolved")
            else:
                require(close < tol, "missed known collision")
            stamps.append(p[-2] / p[-1])
        require(all((y - x) * d > 0 for x, y in pairwise(stamps)), "clock order")
        require(stamps[j].contains(0), "middle clock")
        print(
            "centers",
            i,
            rev,
            "physical endpoints",
            stamps[0].str(10),
            stamps[-1].str(10),
            flush=True,
        )
        top = R(0)
        seen = set()
        tables = set()
        for _ in range(7):
            word, T, index, k, neg, pos = next(lines).split()
            T, index, k, neg, pos = rat(T), int(index), int(k), rat(neg), rat(pos)
            require(word == "sample" and T not in seen, "sample header")
            seen.add(T)
            tables.add(index)
            require(0 <= index <= m and 1 <= k <= nodes - 2, "bracket index")
            lo = Q(k - 1, nodes) - Q(1, 2)
            hi = Q(k + 2, nodes) - Q(1, 2)
            base = d * (index - j) * pitch
            l, r = base + R(lo).atanh(), base + R(hi).atanh()
            require(l < r, "unordered bracket")
            w, z = value(i, l, n), value(i, r, n)
            a, b = w[-2] - T * w[-1], z[-2] - T * z[-1]
            require(a < 0 < b, "independent bracket failure")
            require(
                neg < 0 < pos
                and abs(a - neg) < 4 * (1 + abs(T)) * err
                and abs(b - pos) < 4 * (1 + abs(T)) * err,
                "reported residuals",
            )
            require(abs(a - pos) > err and abs(b - neg) > err, "endpoint mutation")
            y = triples(lines)
            X = positions(i, value(i, l.union(r), n))
            for body in I:
                dev = distance(sub(X[body], y[body]))
                require(dev < R(tol), "position outside tolerance")
                require(abs(y[body][2] + 3 * tol - X[body][2]) > tol, "corruption")
                top = top.max(dev)
            gap = distance(sub(X[i], X[(i + 1) % 3]))
            if T == 0:
                require(index == j and l < 0 < r and gap < tol, "wrong collision")
                require(
                    all(
                        distance(sub(x, q)) < tol
                        for x, q in zip(y, impact(i), strict=True)
                    ),
                    "contact geometry",
                )
            else:
                require(
                    gap > 4 * tol and T * l > 0 and T * r > 0,
                    "outer target is not ordinary",
                )
            print(
                "sample", i, T, "table", index, "pair distance", gap.str(9), flush=True
            )
            answers += 1
        require(all(-q in seen for q in seen) and 0 in seen, "signed queries")
        require(min(seen) < 0 < max(seen) and min(tables) < j < max(tables), "crossing")
        print(
            "PASS",
            i,
            "max error",
            top.str(7),
            "tables",
            sorted(tables),
            "vectors",
            prep,
            total,
            "ops",
            calls,
            flush=True,
        )
        paths += 1
    require(paths > 0, "empty input")
    print(
        "PASS",
        paths,
        "crossings",
        answers,
        "queries",
        answers * 9,
        "position scalars",
        8 * (m + 1) * paths + 5 * answers,
        "mutation checks",
        flush=True,
    )


if __name__ == "__main__":
    ctx.prec = 1024
    for file in sys.argv[1:]:
        audit(Path(file))
