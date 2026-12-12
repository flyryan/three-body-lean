"""Check large encounter indices, neighboring times and two expansion orders.

The comparison against a separate three-body integrator belongs to the
full experiment. This replay uses only the expansion and interval bounds.
"""

import sys
from fractions import Fraction as F
from pathlib import Path
from time import perf_counter

from flint import arb, ctx

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from src import cycle_jump as jump


def flatten(rows):
    return tuple(x for row in rows for x in row)


def rat(x):
    return F(int(x.numerator), int(x.denominator))


def bound(x):
    def get(q):
        m, k = q.man_exp()
        return int(m) * 2 ** int(k) if k >= 0 else F(int(m), 2 ** int(-k))

    return get(x.lower()), get(x.upper())


def long_jump(seed):
    d = F(1, 2**96)
    end = 2**43
    N = 2**40
    start = perf_counter()
    expansion = jump.Expansion(seed, 12, True)
    block = expansion.specialize(d, end)
    assert rat(block.tail) < F(1, 2**583)
    radius = F(1, 2**350)
    count = block.count(N, radius)
    assert count == 699970842190
    before, after = [block.minimum(k, radius) for k in (count, count + 1)]
    assert before.time < N < after.time
    if seed.symmetric:
        assert before.time.overlaps(block.collision(count, radius).time)
    else:
        change = before.gap - arb(9) / 25
        assert change > arb("4.95e-76") and change < arb("4.96e-76")
    print("Exact count", count, "neighbors", before.time.str(32), after.time.str(32))
    if seed.symmetric:
        read = block.collision(N, F(1, 2**350))
        delta = read.time - (N - arb(1) / 2) * arb.pi() / 2
        assert all(0 in z for z in read.x)
        print(
            "Collision",
            N,
            "time",
            read.time.str(58),
            "isolated-Kepler time change",
            delta.str(16),
        )
        assert delta < 0
        assert all(0 in (a - b) for a, b in zip(*read.positions[:2], strict=True))
    else:
        read = block.at_time(N, 2 * N, F(1, 2**350), 12)
        assert N in read.time
        print(
            "Unequal at",
            N,
            "gap",
            read.gap.str(58),
            "out of inner plane",
            read.x[1].str(16),
        )
        assert read.x[1] > arb("3.38e-76") and read.x[1] < arb("3.39e-76")
    all_results = (read.phase, read.time, *flatten(read.positions), *read.x, *read.y)
    widths = [h - l for l, h in map(bound, all_results)]
    print(
        "Maximum width", float(max(widths)), "elapsed seconds", perf_counter() - start
    )
    assert max(widths) < F(1, 10**102)
    # Intentionally repeat with a different truncation, precision and bracket.
    with ctx.workprec(590):
        other = jump.Expansion(seed, 10).specialize(d, end)
        if seed.symmetric:
            new = other.collision(N, F(1, 2**305))
        else:
            new = other.at_time(N, read.phase.mid(), F(1, 2**305), 2)
        for a, b in zip(
            all_results,
            (new.phase, new.time, *flatten(new.positions), *new.x, *new.y),
            strict=True,
        ):
            assert a.overlaps(b)
    higher = shorter(seed)
    for a, b in zip(
        all_results,
        (
            higher.phase,
            higher.time,
            *flatten(higher.positions),
            *higher.x,
            *higher.y,
        ),
        strict=True,
    ):
        assert a.overlaps(b)
    return expansion


def shorter(seed):
    table = jump.Expansion(seed, 23, True)
    for exponent, index_bits, error_bits in ((15, 7, 80), (30, 20, 110)):
        n = 1 << index_bits
        block = table.specialize(F(1, 1 << exponent), 4 * n)
        if seed.symmetric:
            p = block.collision(n, F(1, 1 << error_bits))
            x = p.time - (n - arb(1) / 2) * arb.pi() / 2
            assert x < 0 and 0 in p.gap
            assert abs(x) > arb("2.9e-12" if exponent == 15 else "6.8e-22")
        else:
            p = block.at_time(n, 2 * n, F(1, 1 << error_bits), 12)
            x = p.x[1]
            assert x > arb("3.95e-13" if exponent == 15 else "1.15e-22")
            assert n in p.time
        print(
            "Shorter jump",
            exponent,
            n,
            "time",
            p.time.str(29),
            "departure from isolated pair",
            x.str(13),
        )
    # Cross-check the large jump with a still higher order.
    n = 1 << 40
    b = table.specialize(F(1, 2**96), 1 << 43)
    value = (
        b.collision(n, F(1, 2**430))
        if seed.symmetric
        else b.at_time(n, 2 * n, F(1, 2**430), 12)
    )
    return value


def verify():
    with ctx.workprec(720):
        for seed in jump.unequal(), jump.perpendicular():
            table = long_jump(seed)
            for trial in (
                lambda table=table: table.specialize(F(1, 256), 1),
                lambda table=table: table.specialize(F(1, 2**40), 10).at(11),
                lambda table=table: table.specialize(F(1, 2**23), 16).collision(
                    35, F(1, 2**89)
                ),
            ):
                try:
                    trial()
                except ValueError:
                    continue
                raise AssertionError("Bad bound accepted")
    print("Both counts, late position intervals and input checks passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O so the checks run.")
    verify()
