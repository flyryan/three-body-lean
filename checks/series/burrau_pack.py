"""Propose integer witnesses from the public time-72 trajectory file.

These proposals carry no mathematical authority. Every accepted step must
reduce to true in the kernel against the specified physical endpoints.
"""

from fractions import Fraction as F
from pathlib import Path
from time import monotonic

from flint import fmpz_poly as P
from newton_propose import PAIRS, cost, low
from newton_reprice import ceil, norm
from newton_tight import barriers, upper


def release():
    return (
        [1, 3, 0, -2, -1, 0, 1, -1, 0],
        [0] * 9,
        F(2, 1 << 1200),
        F(2, 1 << 1200),
        F(0),
    )


def panels(file):
    with Path(file).open() as src:
        for j, row in enumerate(src):
            k, h, _, _, _ = row.split()
            polys = [P(list(map(int, next(src).split()))) for _ in range(12)]
            yield j, int(k), F(h), polys[:9], polys[9:]


def at0(q, i):
    return [int(z[i]) for z in q]


def at1(q, i):
    return [int((z.derivative() if i else z)(1)) for z in q]


def makeopt(p, w, S, H, n):
    obs = []
    m = (3, 4, 5)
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
    L = upper(
        4
        * H**2
        * max(
            F(4) / x**3 + F(5) / z**3,
            F(5) / y**3 + F(3) / x**3,
            F(3) / z**3 + F(4) / y**3,
        )
    )
    E = F(tol, S) * (3 + 12 * 2501 * (1 + 2500 * 2501))
    a = S * eq + norm([S * c - u for c, u in zip(q, at0(p, 0))]) + 1
    b = S * H * ev + norm([S * H * c - u for c, u in zip(v, at0(p, 1))])
    a1, b1 = barriers(a, b, E, L)
    rq = ceil(a1)
    rv = ceil(max(b1, E + L * rq) / H)
    if (H * S).denominator != 1 or not 0 < H <= 1 or min(g) < F(1, 2500):
        raise ValueError(f"clock/gap {j} {H} {min(map(float, g))}")
    if min(roots) < 10000 * (2 * rq + 2500 * F(tol, S)):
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
    return (bits, n, A - 1, bias, S, int(H * S), p, obs, rq, rv), nxt


def triple(xs):
    if len(xs) == 9:
        return triple([triple(xs[i : i + 3]) for i in (0, 3, 6)])
    return "(" + ", ".join(xs) + ")"


def header():
    return (
        Path(__file__).parents[1] / "burrau" / "TileReader.lean"
    ).read_text() + "\nnamespace ThreeBody.Space.Newton.Radix\n"


def write(root, j, tile):
    bits, n, cap, bias, S, ticks, p, obs, rq, rv = tile
    vals = [bits, n, (n - 1).bit_length(), cap, bias, S, ticks]
    width = bits // 8
    if width * 8 != bits:
        raise ValueError("bits")

    def num(x):
        return x.to_bytes((x.bit_length() + 7) // 8, "big")

    with (root / f"tile{j:04d}.bin").open("wb") as f:

        def put(d):
            f.write(len(d).to_bytes(4, "big"))
            f.write(d)

        for x in vals:
            put(num(x))
        for z in p + obs:
            vs = list(reversed(list(map(int, z.coeffs()))))
            if len(vs) > n or any(abs(x) > cap for x in vs):
                raise ValueError("packing")
            for sign in (1, -1):
                put(
                    b"".join(
                        max(0, sign * c).to_bytes(width, "big") for c in vs
                    ).lstrip(b"\0")
                )
        put(num(rq))
        put(num(rv))
    return f'packedTile("{root}/tile{j:04d}.bin")'


def node(tile, time):
    _, _, _, _, S, h, p, _, rq, rv = tile
    t = time * (1 << 28)
    if t.denominator != 1:
        raise ValueError("time grid")
    return f"(mark {int(t)} {S} {h} {rq} {rv}\n  {triple(list(map(str, at1(p, 0))))}\n  {triple(list(map(str, at1(p, 1))))})"


def name(j):
    return f"part{j:04d}"


def file(j):
    return f"Block{j:04d}"


def combine(proofs):
    if len(proofs) == 1:
        return proofs[0]
    i = len(proofs) // 2
    return f"(.join {combine(proofs[:i])} {combine(proofs[i:])})"


def output(root, begin, end, body, start, close):
    text = header() + "".join(body)
    text += f"""
public theorem {name(begin)} : Ledger {start} {close} :=
    {combine([f"proof{j:04d}" for j in range(begin, end)])}

end ThreeBody.Space.Newton.Radix
"""
    (root / (file(begin) + ".lean")).write_text(text)


def generate(wtn, limit, chunk):
    out = "BurrauProof"
    root = Path(out)
    root.mkdir()
    prev = release()
    start = monotonic()
    prior = "release"
    begin, parts = 0, []
    segStart = prior
    blocks = []
    end = 0
    for row in panels(wtn):
        j = row[0]
        tile, prev = proposal(row, prev)
        end = j + 1
        if prev[-1] > 72:
            raise ValueError("overrun")
        nxt = "Burrau.terminal" if prev[-1] == 72 else node(tile, prev[-1])
        body = write(root, j, tile)
        parts.append(f"""
private noncomputable def g{j:04d} : Tile := {body}
private theorem proof{j:04d} : Ledger {prior} {nxt} :=
    .step g{j:04d} (by decide +kernel)
""")
        prior = nxt
        if len(parts) >= chunk or prev[-1] == 72 or end == limit:
            output(root, begin, end, parts, segStart, nxt)
            blocks.append(begin)
            print(
                file(begin),
                end,
                prev[-1],
                float(prev[-1]),
                round(monotonic() - start, 2),
                flush=True,
            )
            parts = []
            begin, segStart = end, nxt
        if prev[-1] == 72 or end >= limit:
            break
    if end != limit or (limit == 3896 and prev[-1] != 72):
        raise ValueError("incomplete proof input")
    print(
        "packed",
        end,
        "steps into",
        len(blocks),
        "blocks",
        round(monotonic() - start, 2),
        flush=True,
    )
    return blocks
