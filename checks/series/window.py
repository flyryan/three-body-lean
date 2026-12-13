"""Check reusable position tables against the initial Newtonian acceleration and a jerk bound."""

import argparse
from pathlib import Path

from cartesian import DT, TOL, I, cases, local_bound, parse
from equations import require
from flint import arb as R
from flint import ctx
from flint import fmpq as Q
from recenter import tight_terms
from reuse import depth, ops


def groups(chain):
    if chain:
        times = [Q(k, 10**8) for k in (-8, -4, -1, 0, 1, 4, 8)]
        yield next(cases()), Q(1, 10**20), times, 2, 90, 141
    else:
        for case in cases():
            yield case, TOL, (-DT, Q(0), DT), 0, 116, 178


def inputs(chain):
    for (_, m, g, x, v, _), tol, times, *_ in groups(chain):
        print(*m, g, *sum(x, ()), *sum(v, ()), tol, *times)


def metadata(lines, fields):
    row = next(lines).split()
    require(row[::2] == fields.split(), "missing field or unsuccessful query")
    require(len(row) == 2 * len(fields.split()), "number of fields")
    return row[1::2]


def within(x, approx, tail, tol):
    err = sum((x[i] - approx[i]) ** 2 for i in I)
    return err.abs_upper().sqrt() + tail < R(tol)


def check(path, chain):
    ctx.prec = 384
    lines = iter(path.read_text(encoding="ascii").splitlines())
    count = rejected = 0
    for group, (case, tol, times, s, k, b) in enumerate(groups(chain), 1):
        label, m, g, x, v, _ = case
        n = 2**k
        terms = tight_terms(b, s + 1)
        header = list(map(int, metadata(lines, "group steps nodes bits terms")))
        require(header == [group, s, n, b, terms], "plan mismatch")
        vectors, passes, scalar, tests = map(
            int, metadata(lines, "vectors passes ops tests")
        )
        require(vectors == (2 * s + 1) * terms, "coefficient count")
        require(passes == 2 * s + 1, "these examples need only one pass per series")
        require(scalar == passes * sum(ops(terms - 1)), "scalar operation count")
        require(tests == depth(s) + 2 * depth(n), "comparison count")
        used = set()
        for t in times:
            words = metadata(lines, "time tolerance backward step node places")
            require(
                words[:3] == [str(t), str(tol), str(t < 0).lower()], "query mismatch"
            )
            center, node, bits = map(int, words[3:])
            require(0 <= center <= s and 0 <= node <= n, "index outside table")
            used.add(-center if t < 0 else center)
            require(bits >= 65 and 4 < tol * 2 ** (bits - 64) <= 8, "output precision")
            expected, tail = local_bound(m, g, x, v, t, tol)
            result = []
            for i in I:
                row = list(map(parse, next(lines).split()))
                require(
                    len(row) == 3 and all((2**bits * q).denominator == 1 for q in row),
                    "not three dyadic fractions at stated precision",
                )
                require(
                    within(row, expected[i], tail, tol), "position outside allowance"
                )
                # Corrupt each coordinate separately, holding the other two fixed.
                for j in I:
                    bad = row.copy()
                    bad[j] += 4 * tol
                    require(
                        not within(bad, expected[i], tail, tol), "corruption accepted"
                    )
                    rejected += 1
                result.append(row)
            if t:
                require(
                    any(
                        abs(result[i][j] - x[i][j] - t * v[i][j]) > 10 * tol
                        for i in I
                        for j in I
                    ),
                    "acceleration unresolved",
                )
            count += 1
        require(used == ({-1, 0, 1} if chain else {0}), "unexpected set of centers")
        print(
            label,
            len(times),
            "queries, centers",
            sorted(used),
            "vectors",
            vectors,
            "recurrence ops",
            scalar,
        )
    require(next(lines, None) is None, "trailing output")
    print(
        "PASS",
        count,
        "queries,",
        3 * count,
        "positions,",
        rejected,
        "altered coordinates rejected",
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--chain", action="store_true")
    cli.add_argument("results", nargs="?", type=Path)
    args = cli.parse_args()
    if args.results:
        check(args.results, args.chain)
    else:
        inputs(args.chain)
