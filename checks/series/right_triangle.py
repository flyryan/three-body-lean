"""Verify the 36,77,85 orbit from its initial data and replay all nine blocks.

Numerical proposals are untrusted. The kernel checks the clock and all joins,
including the prescribed starting box and required escape conditions.
"""

import argparse
import os
import shutil
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from math import ceil as roundup
from math import log2, sqrt
from pathlib import Path
from time import monotonic

from burrau_kernel import ROOT, audit, check_module
from burrau_pack import at0, at1, combine, file, node, write
from newton_fast import Jets
from newton_propose import PAIRS, cost, low
from newton_reprice import ceil, norm
from newton_tight import barriers, upper
from newton_witness import distances

MASSES = (36, 77, 85)
CLOCK = 1 << 28
STOP = 67


# The seed points are rational. The release is from rest.
def release():
    a, b, c = MASSES
    if a * a + b * b != c * c:
        raise ValueError("Right triangle")
    return (
        [-F(c, 2), 0, 0, F(c, 2), 0, 0, F(b * b - a * a, 2 * c), F(a * b, c), 0],
        [0] * 9,
        F(2, 1 << 152),
        F(2, 1 << 152),
        F(0),
    )


def makeopt(p, w, S, H, n):
    obs = []
    m = MASSES
    rn = [-z.derivative().derivative() * S for z in p]
    err = 0
    for j, (_, i, k) in enumerate(PAIRS):
        q = [p[3 * k + c] - p[3 * i + c] for c in range(3)]
        sq = sum(z * z for z in q)
        T = (sq * w[j]).truncate(n) // (S * S)
        U = (sq * T).truncate(n) // (S * S)
        V = T * H.numerator // H.denominator
        W = w[j].truncate(n) * (H.numerator**2) // (H.denominator**2)
        obs.extend((U, V, W))
        for z in (sq - U * U, U * V - int(H * S * S), U * W - V * V):
            err = max(err, max((abs(int(x)) for x in z.coeffs()), default=0))
        for c, z in enumerate(q):
            qk = z * W
            rn[3 * i + c] += qk * m[k]
            rn[3 * k + c] -= qk * m[i]
    for z in rn:
        err = max(err, max((abs(int(x)) for x in z.coeffs()), default=0))
    return obs, 1 << err.bit_length()


def proposal(data, prev):
    j, k, H, p, w = data
    q, v, eq, ev, t = prev
    S = 1 << k
    n = max(map(len, p + w))
    n = max(n, 3)
    obs, bias = makeopt(p, w, S, H, n)
    A = 1 << (k + 16)
    bits = 2 * k + 88
    tol = (2 * n + 8) * bias
    roots = [low(obs[i]) for i in (0, 3, 6)]
    g = [F(r, S) * F(9999, 10000) for r in roots]
    x, y, z = g
    D, B, C = MASSES
    L = upper(
        4
        * H**2
        * max(
            F(B) / x**3 + F(C) / z**3,
            F(C) / y**3 + F(D) / x**3,
            F(D) / z**3 + F(B) / y**3,
        )
    )
    E = F(tol, S) * (3 + sum(MASSES) * 1001 * (1 + 1000 * 1001))
    a = S * eq + norm([S * c - u for c, u in zip(q, at0(p, 0))]) + 1
    b = S * H * ev + norm([S * H * c - u for c, u in zip(v, at0(p, 1))])
    a1, b1 = barriers(a, b, E, L)
    rq = ceil(a1)
    rv = ceil(max(b1, E + L * rq) / H)
    if (H * S).denominator != 1 or not 0 < H <= 1 or min(g) < F(1, 1000):
        raise ValueError(f"clock/gap {j} {H} {min(map(float, g))}")
    if min(roots) < 10000 * (2 * rq + 1000 * F(tol, S)):
        raise ValueError(f"clearance {j} {float(F(rq, S))}")
    if any(cost(obs[i]) > S for i in [1, 2, 4, 5, 7, 8]):
        raise ValueError("masses")
    nxt = (
        [F(u, S) for u in at1(p, 0)],
        [F(u, S * H) for u in at1(p, 1)],
        F(rq, S),
        F(rv, S),
        t + H,
    )
    return (bits, n, A - 1, bias, S, int(H * S), p, obs, rq, rv), nxt, min(g)


def header():
    text = (ROOT / "checks" / "burrau" / "TileReader.lean").read_text()
    return (
        text.replace("ThreeBody.SpaceNewtonRadixLedger", "ThreeBody.SpaceFlyoutTriple")
        + "\nnamespace ThreeBody.Space.Newton.Pythagoras\n"
    )


def name(j):
    return f"leg{j:04d}"


def module(prefix, j):
    return f"{prefix}.{file(j)}"


def output(root, begin, end, body, start, close):
    text = header() + "".join(body)
    text += f"""
public theorem {name(begin)} : Route {start} {close} :=
    {combine([f"link{j:04d}" for j in range(begin, end)])}

end ThreeBody.Space.Newton.Pythagoras
"""
    (root / (file(begin) + ".lean")).write_text(text)


def generate(out, bits=232, guard=144, safety=0.122, chunk=48):
    root = Path(out)
    root.mkdir(exist_ok=False)
    prev = release()
    start = monotonic()
    prior = "firstBox"
    begin, parts = 0, []
    segStart = prior
    blocks = []
    worst = F(0)
    gap = F(1)
    jets = Jets(15, products=True)
    j = 0
    k = bits
    try:
        while prev[-1] < STOP:
            q, v, eq, _ev, t = prev
            if eq:
                target = eq.denominator.bit_length() - eq.numerator.bit_length() + guard
                k = max(112, min(bits, 8 * ((target + 7) // 8)))
            S = 1 << k
            Q = [round(x * S) for x in q]
            V = [round(x * S) for x in v]
            d = min(distances(Q, S))
            jets.quiet = max(14, 14 + roundup(-5 * log2(d)))
            hn = max(1, min(CLOCK, int(CLOCK * safety * sqrt(d**3 / sum(MASSES)))))
            while True:
                H = min(F(hn, CLOCK), STOP - t)
                p, w = jets(MASSES, 1, Q, V, H, roundup(k * 0.88) + 8, S)
                if (not min(low(wi) for wi in w) > 0) and hn > 1:
                    hn //= 2
                    continue
                try:
                    tile, after, g = proposal((j, k, H, p, w), prev)
                    break
                except ValueError as exc:
                    if hn <= 1 or "clock" not in str(exc):
                        raise
                    hn //= 2
            prev = after
            worst = max(worst, prev[2], prev[3])
            gap = min(gap, g)
            nxt = "finalBox" if prev[-1] == STOP else node(tile, prev[-1])
            body = write(root, j, tile)
            parts.append(f"""
private noncomputable def g{j:04d} : Tile := {body}
private theorem link{j:04d} : Route {prior} {nxt} :=
    .step g{j:04d} (by decide +kernel)
""")
            prior = nxt
            j += 1
            if len(parts) >= chunk or prev[-1] == STOP:
                output(root, begin, j, parts, segStart, nxt)
                blocks.append(begin)
                parts = []
                print(
                    file(begin),
                    j,
                    "k",
                    k,
                    "time",
                    float(prev[-1]),
                    "gap",
                    float(gap),
                    "error",
                    float(worst),
                    "seconds",
                    round(monotonic() - start, 2),
                    flush=True,
                )
                begin, segStart = j, nxt
    finally:
        jets.close()
    joins = combine([name(i) for i in blocks])
    imports = "\n".join(f"import {module(out, i)}" for i in blocks)
    (root / "Complete.lean").write_text(f"""module

public import ThreeBody.SpaceFlyoutTriple
{imports}

@[expose] public section
namespace ThreeBody.Space.Newton.Pythagoras

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem checked : Route firstBox finalBox :=
  {joins}

end ThreeBody.Space.Newton.Pythagoras
""")
    print("proposal only", j, len(blocks), "max radii", float(worst), "gap", float(gap))
    for y in prev[:2]:
        print([round(float(x), 10) for x in y])
    print("last error", float(prev[2]), float(prev[3]))

    if j != 410 or len(blocks) != 9 or prev[-1] != STOP:
        raise RuntimeError("Expected nine blocks and 410 steps through time 67")
    return [module(out, i) for i in blocks]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path, help="new verification directory")
    parser.add_argument("--jobs", type=int, choices=(1, 2), default=1)
    args = parser.parse_args()
    work = args.out.resolve()
    jets = (ROOT / ".local" / "newton_jets").resolve(strict=True)
    paths = [str(work)] + [
        str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p
    ]
    os.environ["LEAN_PATH"] = os.pathsep.join(paths)
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    work.mkdir(parents=True, exist_ok=False)
    os.chdir(work)
    Path(".local").mkdir()
    shutil.copy2(jets, Path(".local") / "newton_jets")
    Path("logs").mkdir()
    start = monotonic()
    names = generate("RightProof")
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(check_module, names))
    check_module("RightProof.Complete")
    shutil.copyfile(ROOT / "RightTriangle.lean", "RightTriangle.lean")
    check_module("RightTriangle")
    audit(
        [
            "ThreeBody.Space.Newton.Pythagoras." + name
            for name in ("checked", "at_rest", "spatial_perturbations", "two_checks")
        ],
        "RightTriangle",
    )
    print(
        f"Verified and replayed 410 steps, 9 blocks and the all-time theorem in {monotonic() - start:.2f}s."
    )


if __name__ == "__main__":
    main()
