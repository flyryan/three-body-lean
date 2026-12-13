"""Compare the executable integer solver with a Hamiltonian interval calculation."""

import sys
from pathlib import Path

from cases import examples
from certify import TERMS, check, coordinates, distance, locate
from equations import gradient_field, require
from flint import arb as R
from flint import arb_series as S
from flint import ctx
from flint import fmpq as Q


def hamiltonian_rows(ex, count):
    # Expand 1/(1-u^2) directly. Take differences of the Hamiltonian in
    # each of its 24 coordinates to avoid sharing the field implementation.
    rows = [tuple(R(t) for t in ex.initial)]
    for j in range(count - 1):
        ctx.cap = j + 1
        jets = tuple(S(list(v)) for v in zip(*rows, strict=True))
        rhs = gradient_field(ex.system, jets)
        require(all(v.prec > j for v in rhs), "insufficient series precision")
        rows.append(
            tuple(
                ex.system.width * sum(v[i] for i in range(j, -1, -2)) / (j + 1)
                for v in rhs
            )
        )
    return rows


def values(line, count):
    ints = list(map(int, line.split()))
    require(len(ints) == 2 * count and min(ints[1::2]) > 0, "fraction format")
    return tuple(Q(a, b) for a, b in zip(ints[::2], ints[1::2], strict=True))


def test(path):
    ctx.prec = 1152
    lines = iter(path.read_text(encoding="ascii").splitlines())
    unique = 0
    total = 0
    passed = 0
    for idx, ex in enumerate(examples()):
        dt = Q(1, 10 ** (35 if ex.contact is not None else 11))
        tol = Q(1, 10 ** (27 if ex.contact is not None else 17))
        reference = hamiltonian_rows(ex, TERMS)
        used = set()
        for t in (-dt, Q(0), dt):
            case, n, bits = map(int, next(lines).split())
            require(case == idx and n in (8, 16, 32, 64), "order or case")
            require(bits == 8 * n + 32, "bit count")
            time, left, right, f, g = values(next(lines), 5)
            position = values(next(lines), 9)
            error = Q(1, 2**bits)
            require(abs(t - time) <= error, "clock input")
            require(abs(f - Q(1, 4)) <= error and abs(g - Q(5, 8)) <= error, "weights")
            for j in range(n):
                actual = values(next(lines), 26)
                for i, a in enumerate(actual):
                    require(abs(reference[j][i] - a) < R(error), f"entry {idx} {j} {i}")
                    used.add((j, i))
                    total += 1
            # This check verifies the emitted endpoints against the original
            # time. The tighter position check below uses a fresh bracket.
            require(check(ex.system, reference, t, 4 * tol, left, right), "bracket")
            (xyz, _, _, _), a, b, _ = locate(ex.system, reference, t, tol / 4)
            require(a < right and left < b, "disjoint brackets")
            if t == 0:
                require(left < 0 < right, "time origin not enclosed")
                xyz = coordinates(ex.system, reference[0])
                if ex.contact is not None:
                    require(distance(xyz, ex.contact).contains(0), "contact missing")
            elif ex.contact is not None:
                require(distance(xyz, ex.contact) > R(4 * tol), "unresolved close pair")
            for p, q in zip(position, (v for row in xyz for v in row), strict=True):
                require(abs(q - p) < R(tol), "position")
            passed += 1
            print(ex.label, "time", t, "terms", n, "bits", bits, "PASS", flush=True)
        unique += len(used)
    require(next(lines, None) is None, "trailing data")
    require(passed == 12, "missing forecasts")
    print("PASS", passed, "forecasts,", total, "entries,", unique, "distinct indices")


if __name__ == "__main__":
    test(Path(sys.argv[1]))
