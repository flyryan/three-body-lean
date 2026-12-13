"""Independent series composition, return trips and shifted-contact checks.

Let c(t) solve dc/dt = width * sphereField(c). The original disk series
is c(atanh z). Compute the partial sum in z, not the infinite composition.
All coefficients of atanh are nonnegative, so at |z|=1/2 its powers have
a simple majorant. See docs/Steps.md for the estimate.
"""

import json
from functools import lru_cache

from cases import examples
from certify import coordinates
from equations import dot, field, require
from flint import arb as R
from flint import arb_series as S
from flint import ctx
from flint import fmpq as Q
from flint import fmpq_series as QS
from recenter import (
    HERE,
    M,
    P,
    accurate,
    allowance,
    around,
    gaps,
    load_trace,
    run,
    save_trace,
    scaled_error,
    shrink,
    terms,
    time_ball,
)


@lru_cache(None)
def weights(N):
    # c(atanh u) truncated in u. All weights are exact rational numbers.
    bound = Q(11, 10)
    require(1 + Q(16, 20480) * (12 * bound**8 + 39 * bound**10) <= bound, "majorant")
    J = 1
    while (bound / 24**J) > Q(1, 2 ** (N + 16)):
        J += 1
    J = min(J, N)
    ctx.cap = N
    inner = QS([Q(1, j) if j % 2 else Q(0) for j in range(N)])
    power = QS([Q(1)])
    ws = []
    for j in range(J):
        require(power.prec >= N, "wrong composition length")
        w = sum(power[k] * Q(1, 2**k) for k in range(N))
        require(0 < w <= Q(2, 3) ** j, "composition radius")
        ws.append(w)
        power *= inner
    return tuple(ws), bound / 24**J if J < N else Q(0)


def composed(data, c, sign, N):
    # No lag in this recurrence. Direct ordinary jets, then the exact
    # coefficients of the finite composition polynomial.
    ws, tail = weights(N)
    rows = [tuple(R(q) for q in c)]
    delta = R(data.width)
    for m in range(len(ws) - 1):
        ctx.cap = m + 1
        rhs = field(data, tuple(S(list(col)) for col in zip(*rows, strict=True)))
        require(all(t.prec > m for t in rhs), "insufficient local jet order")
        rows.append(tuple(delta * t[m] / (m + 1) for t in rhs))
    # Parity of atanh^j equals parity of j.
    return tuple(
        sum(R(q * sign**j) * xs[j] for j, q in enumerate(ws)) + R(0, R(tail))
        for xs in zip(*rows, strict=True)
    )


def trip(ex):
    # High-order outward reference followed by a full reunion with the
    # starting state. No equality of the intermediate centers is assumed.
    N = terms(P, 2 * M)
    path = [1] * M + [-1] * M
    zs, rows = run(ex, N, path, engine=composed)
    end = zs[-1]
    actual = allowance(N, 2 * M, False)
    require(accurate(end, ex.initial, actual), "return missed the known start")
    require(accurate(end, ex.initial, Q(1, 2**P)), "return missed target precision")
    require(not accurate(zs[M], ex.initial, Q(1, 2**P)), "stationary negative control")
    t = time_ball(zs[M], allowance(N, M, False))
    require(t > 0, "outbound state")
    ret = time_ball(end, actual)
    require(ret.contains(0), "return clock not zero")
    trace = save_trace(ex, "out-return", N, path, rows)
    print(ex.label, "out-return", t.str(24), flush=True)
    return {
        "N": N,
        "steps": 2 * M,
        "composition_orders": len(weights(N)[0]),
        "trace": trace,
        "forward_time": t.str(28),
        "return_time": ret.str(15),
        "return_block_error_below": str(actual),
    }, zs


def continuous_test(ex):
    # The bound applies for every real instant in [-12*width,12*width].
    # It uses a maximum-deviation estimate and one derivative component.
    z = ex.initial
    M0 = ex.system
    dy = field(M0, z)
    d2 = max(
        [dot(dy[i : i + 4], dy[i : i + 4]) for i in range(0, 24, 4)]
        + [dy[24] ** 2, dy[25] ** 2]
    )
    t = 12 * M0.width
    drift = Q(486 * 12, 20480)
    factor = drift / (1 - drift)
    require(factor < Q(2, 5) and Q(9, 16) * M < 12, "time/field comparison")
    spread2 = d2 * (t / (1 - drift)) ** 2
    require(z[-1] > 0 and spread2 < z[-1] ** 2, "height separation")
    for i in range(3):
        if ex.contact == i:
            # The third component of the colliding root is strictly increasing.
            require(all(q == 0 for q in z[4 * i : 4 * i + 4]), "missing exact contact")
            d = dy[4 * i + 2]
            require(d > 0 and d * d > factor**2 * d2, "transverse component test")
        else:
            root = z[4 * i : 4 * i + 4]
            require(dot(root, root) > spread2, "nearby second contact")
    return {
        "field_norm_squared": str(d2),
        "absolute_sphere_time_radius": str(t),
        "field_change_factor": str(factor),
        "displacement_bound_squared": str(spread2),
        "collisions_in_open_interval": int(ex.contact is not None),
    }


def crossing(ex):
    # A real start one half-chain *before* the known seed. The negative leg
    # has extra accuracy so its certified error fits the initial rounding budget.
    n = M // 2
    N = terms(P, M)
    N0 = terms(N + 4, n)
    before = [-1] * n
    zs, bs = run(ex, N0, before, engine=composed)
    seederr = allowance(N0, n, False)
    pre = save_trace(ex, "prepare", N0, before, bs)
    path = [1] * M
    z, cs = run(ex, N, path, initial=zs[-1], initial_err=seederr, engine=composed)
    trace = save_trace(ex, "across", N, path, cs)
    times = []
    mindist = []
    for j, row in enumerate(z):
        err = allowance(N, j, False)
        t = time_ball(row, err)
        if j < n:
            require(t < 0, "negative-time side")
        elif j > n:
            require(t > 0, "positive-time side")
        else:
            require(
                t.contains(0), "midpoint clock failed to enclose exact contact time"
            )
            require(accurate(row, ex.initial, err), "midpoint missed exact known seed")
            exactpos = coordinates(ex.system, ex.initial)
            boxes = coordinates(ex.system, tuple(around(q, err) for q in row))
            require(
                all(
                    b.contains(w)
                    for p0, q0 in zip(boxes, exactpos, strict=True)
                    for b, w in zip(p0, q0, strict=True)
                ),
                "midpoint positions",
            )
        ds = gaps(row, err)
        if j != n or ex.contact is None:
            require(all(r > 0 for r in ds), "undecided discrete separation")
        else:
            require(ds[ex.contact].contains(0), "binary excluded")
            require(
                all(r > 0 for i, r in enumerate(ds) if i != ex.contact), "other edges"
            )
        times.append(t.str(25))
        mindist.append([r.str(12) for r in ds])
    require(time_ball(z[0], allowance(N, 0, False)) < 0, "start time negative")
    require(
        not accurate(z[n - 1], ex.initial, allowance(N, n - 1, False)),
        "off-by-one control",
    )
    print(ex.label, "crossing", times[n - 1 : n + 2], flush=True)
    return {
        "trace": trace,
        "preparation": pre,
        "N": N,
        "N_preparation": N0,
        "prior_start_error": str(seederr),
        "known_zero_step": n,
        "time_by_step": times,
        "all_gaps_by_step": mindist,
        "midpoint_positions": [[x.str(28) for x in q] for q in boxes],
    }


def crosscheck(ex, ref):
    counts = []
    for kind in ("short", "baseline"):
        N, vs = load_trace(ex, kind)
        ctx.prec = N + 104
        for i, v in enumerate(vs):
            err = allowance(N, i, kind == "short") + allowance(
                terms(P, 2 * M), i, False
            )
            require(accurate(v, ref[i], err), "high-order check")
            if i > 0:
                yy = composed(ex.system, shrink(vs[i - 1]), 1, N)
                require(
                    all(z < 1 for z in scaled_error(yy, v, N)), "composition vs disk"
                )
        counts.append(len(vs) - 1)
    return sum(counts)


def main():
    results = []
    for ex in examples():
        ref, _ = trip(ex)
        c = crossing(ex)
        continuous = continuous_test(ex)
        results.append(
            {"case": ex.label, "out_return": ref, "across": c, "uniform": continuous}
        )
    # Comparisons can be repeated independently after the baseline has run.
    (HERE / "reference.json").write_text(json.dumps(results, indent=2) + "\n")
    print("All return and shifted-contact checks passed.", flush=True)


def compare():
    count = 0
    for ex in examples():
        _, zs = load_trace(ex, "out-return")
        count += crosscheck(ex, zs)
    print(f"All {count} direct resets verified again by the composition algorithm.")


if __name__ == "__main__":
    import sys

    if sys.argv[1:] == ["--compare"]:
        compare()
    else:
        require(len(sys.argv) == 1, "expected no arguments or --compare")
        main()
