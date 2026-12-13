"""Validate rounded local steps against each of the four real fixtures.

Default mode uses the original disk recurrence through all N terms at
EVERY new center. Each center is the rounded result of the previous step.
The error test is performed on the whole interval before accepting a reset.
"""

import argparse
import json
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from cases import examples
from certify import jets
from equations import dot, parts, require, scale, sub
from flint import arb as R
from flint import ctx
from flint import fmpq as Q
from recurrence import horner

HERE = Path(__file__).resolve().parents[2] / ".local" / "steps"
BLOCKS = tuple((i, i + 4) for i in range(0, 24, 4)) + ((24, 25), (25, 26))
P = 80
M = 20
GROW = Q(25, 24)


def terms(bits, steps):
    return bits + 3 * steps + 2


def tight_terms(bits, steps):
    return max(bits, 4) + (steps + 15) // 16 + 9


def allowance(N, index, tight):
    if tight:
        return (507 * GROW**index - 504) / 2**N
    return Q(3 * 8**index, 2**N)


def around(q, err):
    return R(q) + R(0, R(err))


def shrink(z):
    # SpatialShrink.shrink uses all 24 phase coordinates, the time and h.
    require(
        len(z) == 26 and all(type(x) is Q for x in z), "rounded center must be rational"
    )
    sq = dot(z, z)
    out = scale(2 / (1 + sq), z)
    require(dot(out, out) <= 1, "center correction did not enter the closed ball")
    return out


def floor_dyadic(x, bits):
    require(x.is_finite(), "non-finite interval")
    m, e = x.mid().man_exp()
    s = int(e) + bits
    a = int(m)
    return a << s if s >= 0 else a >> -s


def scaled_error(z, y, N):
    # Squared Euclidean norm within each of 8 real blocks.
    require(len(z) == len(y) == 26, "dimension mismatch")
    diff = tuple((a - R(b)) * (1 << N) for a, b in zip(z, y, strict=True))
    blocks = tuple(sum(d * d for d in diff[i:j]) for i, j in BLOCKS)
    return blocks


def rounded(z, N):
    k = N + 4
    grid = [floor_dyadic(x, k) for x in z]
    y = tuple(Q(x, 1 << k) for x in grid)
    bounds = scaled_error(z, y, N)
    require(all(b < 1 for b in bounds), "uncertified rounding step")
    # Reject an intentionally shifted component by more than the contract.
    bad = (y[0] + Q(4, 1 << N),) + y[1:]
    require(scaled_error(z, bad, N)[0] > 1, "shifted reset was not rejected")
    # Aggregate with a simple exact cutoff usable as an audit statistic.
    require(all(b < R(1) / 16 for b in bounds), "less than 2 guard bits")
    return y, grid


def direct(data, c, direction, N):
    values = jets(data, tuple(R(x) for x in c), N)
    return horner(values, R(direction) / 2)


def time_ball(z, err):
    h = around(z[-1], err)
    require(h > 0, "height not separated from zero")
    return around(z[-2], err) / h


def gaps(z, err):
    enclosures = tuple(around(x, err) for x in z)
    roots, _, _, h = parts(enclosures)
    require(h > 0, "invalid height for gaps")
    return tuple(dot(u, u) / (h * h) for u in roots)


def accurate(z, y, err):
    # Exact rational comparison when both arguments are grids.
    d = sub(z, y)
    return all(dot(d[i:j], d[i:j]) < err * err for i, j in BLOCKS)


def run(ex, N, path, initial=None, initial_err=0, engine=direct):
    ctx.prec = N + 104
    seed = ex.initial if initial is None else initial
    z, numbers = rounded(tuple(around(q, initial_err) for q in seed), N)
    states = [z]
    rows = [numbers]
    for sign in path:
        require(sign in {-1, 1}, "step must be signed half")
        val = engine(ex.system, shrink(z), sign, N)
        z, numbers = rounded(val, N)
        states.append(z)
        rows.append(numbers)
    return states, rows


def save_trace(ex, name, N, path, rows):
    folder = HERE / "reset_traces"
    folder.mkdir(parents=True, exist_ok=True)
    dest = folder / f"{ex.label}-{name}.json"
    data = {
        "system": ex.label,
        "N": N,
        "scale_bits": N + 4,
        "signed_half_steps": path,
        "integer_vectors": rows,
    }
    dest.write_text(json.dumps(data, separators=(",", ":")) + "\n")
    return str(dest.relative_to(HERE))


def load_trace(ex, name):
    data = json.loads((HERE / "reset_traces" / f"{ex.label}-{name}.json").read_text())
    N = data["N"]
    require(data["scale_bits"] == N + 4 and data["system"] == ex.label, "wrong trace")
    return N, [
        tuple(Q(x, 1 << (N + 4)) for x in row) for row in data["integer_vectors"]
    ]


def primary(task):
    label, tight = task
    ex = next(x for x in examples() if x.label == label)
    N = (tight_terms if tight else terms)(P, M)
    path = [1] * M
    kind = "short" if tight else "baseline"
    print(f"begin {label} {kind} N={N}", flush=True)
    states, rows = run(ex, N, path)
    ts = []
    for i, z in enumerate(states):
        err = allowance(N, i, tight)
        require(err < Q(1, 2**P), "propagation budget")
        # The physical clock changes very little near a binary.
        t = time_ball(z, err)
        ts.append(t.str(28))
        if i == M:
            require(t > 0, "clock advance unresolved")
            require(all(r > 0 for r in gaps(z, err)), "ordinary final state unresolved")
    dest = save_trace(ex, kind, N, path, rows)
    print(f"pass {label} {kind} terms={M * N} time={ts[-1]}", flush=True)
    return {
        "case": ex.label,
        "kind": kind,
        "order": N,
        "steps": M,
        "total_terms": N * M,
        "trace": dest,
        "precision_bits": N + 104,
        "time_by_step": ts,
        "final_block_error_upper": R(err).str(12),
        "final_gaps": [x.str(20) for x in gaps(states[-1], err)],
        "rounding_contracts": M + 1,
        "rejected_shifted_resets": M + 1,
        "all_rounding_errors_below_one_quarter_of_allowance": True,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=1)
    jobs = ap.parse_args().jobs
    require(1 <= jobs <= 4, "choose between 1 and 4 workers")
    require(GROW**16 < 2 and allowance(0, 0, True) + 504 < 2**9, "budget arithmetic")
    # Enclose both sides of the one-term cutoff independently of the Lean proof.
    ctx.prec = 192
    q = R(Q(3**M - 1, 3**M + 1))
    first = 135687317688
    require(3 * q ** (first - 1) / (1 - q) > R(1) / 2**P, "lower comparison")
    require(3 * q**first / (1 - q) < R(1) / 2**P, "upper comparison")
    tasks = [(ex.label, tight) for ex in examples() for tight in (True, False)]
    if jobs == 1:
        results = list(map(primary, tasks))
    else:
        with ProcessPoolExecutor(max_workers=jobs) as pool:
            results = list(pool.map(primary, tasks))
    for ex in examples():
        a, vs = load_trace(ex, "baseline")
        b, ws = load_trace(ex, "short")
        require(
            all(
                accurate(v, w, allowance(a, i, False) + allowance(b, i, True))
                for i, (v, w) in enumerate(zip(vs, ws, strict=True))
            ),
            "inconsistent runs",
        )
    report = {
        "requested_state_bits": P,
        "steps": M,
        "single_center_first_passing": first,
        "direct_runs": results,
    }
    (HERE / "recenter.json").write_text(json.dumps(report, indent=2) + "\n")
    print("All original disk-recurrence checks passed.", flush=True)


if __name__ == "__main__":
    main()
