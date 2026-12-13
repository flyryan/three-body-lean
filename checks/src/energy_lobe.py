"""Energy diagram at a nearly flat triangle. See research/first_lobe.md.

G=1 and unit masses. The independent energy coordinate ell is E*r at
the first alignment in the ejection direction. K=E*r at measurement.
The line data at ell=0 use a validated analytic tail, not a shooting guess.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache

from . import deadline as d
from . import global_taylor as gt
from . import isosceles_collapse as iso
from .validated_three_body import Interval as I
from .validated_three_body import UnverifiedStep


@dataclass(frozen=True)
class Derivatives:
    a: object
    da: object
    dda: object

    def __add__(self, b):
        if isinstance(b, Derivatives):
            return Derivatives(self.a + b.a, self.da + b.da, self.dda + b.dda)
        return Derivatives(self.a + b, self.da, self.dda)

    __radd__ = __add__

    def __neg__(self):
        return Derivatives(-self.a, -self.da, -self.dda)

    def __sub__(self, b):
        return self + (-b)

    def __mul__(self, b):
        if isinstance(b, Derivatives):
            return Derivatives(
                self.a * b.a,
                self.a * b.da + self.da * b.a,
                self.dda * b.a + 2 * self.da * b.da + self.a * b.dda,
            )
        return Derivatives(self.a * b, self.da * b, self.dda * b)

    __rmul__ = __mul__

    def sqrt(self):
        s = self.a.sqrt()
        z = s.reciprocal() / 2
        p = self.da * z
        return Derivatives(s, p, (self.dda - 2 * p.square()) * z)


def flatten(xx):
    return tuple(z for key in ("a", "da", "dda") for z in (getattr(v, key) for v in xx))


def jets(row):
    return tuple(
        Derivatives(*u) for u in zip(row[:7], row[7:14], row[14:], strict=True)
    )


def rate(y, rt):
    s, c, w, v, A, B, K = y
    return (
        c * w,
        -s * w,
        (s * A * A * F(1, 2) - 4 * s * c * B * B * B) * rt - w * v * F(1, 2),
        w * w * F(1, 2) + K,
        A * A * s * w,
        -2 * s * c * w * B * B * B,
        K * v,
    )


@lru_cache(maxsize=8)
def anchor(mesh=0):
    bits = 288 + 48 * mesh
    y = d.seed(F(1), bits, 57 + 6 * mesh)
    rt = I.point(2, bits).sqrt()

    def f(r):
        return iso.shape_field(r, rt)

    freq = 25 + 4 * mesh
    cells = gt.integrate_graph(
        *d._graph(y, f),
        y,
        F(1, freq),
        5 * freq,
        56 + 4 * mesh,
        guard_bits=10,
        signed_order=14 + 2 * mesh,
        block=16,
    )
    line = iso.locate(cells, 0, 0, rounds=164)[0]
    turn = iso.locate(cells, 2, 0, rounds=164)[0]
    if not (
        0 < line.left < line.right < turn.left
        and turn.right - line.left < F(5, 8)
        and turn.orientation == -1
    ):
        raise UnverifiedStep("First excursion")
    return line, turn, cells


def initial(line, low, high, *, jets_order=2):
    bits = line.state[0].bits
    if not 0 <= low <= high <= F(1, 10):
        raise ValueError("Line comparison interval")
    zero = I.point(0, bits)
    one = I.point(1, bits)
    z = Derivatives(zero, zero, zero)
    unity = z + 1
    ell = I.bounds(low, high, bits)
    zscale = F(1, 64)
    E = Derivatives(ell, one * zscale, zero)
    v, T = line.state[3], line.state[6]
    a = v * T * F(3, 2) - 1
    d0 = v.square() / 2
    b = I.bounds(-F(1, 20), 0, bits)
    D = Derivatives(
        d0 + a * ell + b * ell.square() / 2,
        (a + b * ell) * zscale,
        b * zscale**2 if jets_order > 1 else zero,
    )
    w = (((-D) + I.point(2, bits).sqrt() * F(5, 2)) * 2).sqrt()
    R = ((D + E) * 2).sqrt()
    return flatten((z, unity, w, R, unity, unity, E))[: 7 * (1 + jets_order)]


def transport(line, low, high, *, mesh=0, jets_order=2):
    bits = line.state[0].bits
    rt = I.point(2, bits).sqrt()
    y = initial(line, low, high, jets_order=jets_order)

    def rhs(row):
        if jets_order == 0:
            return rate(row, rt)
        if jets_order == 1:
            row = row + (row[0] * 0,) * 7
        return flatten(rate(jets(row), rt))[: len(y)]

    freq = 40 + 20 * mesh
    return gt.integrate_graph(
        *d._graph(y, rhs),
        y,
        F(1, freq),
        9 * freq // 10,
        30 + 4 * mesh,
        guard_bits=4,
        signed_order=11 + mesh,
        block=18 + 2 * mesh,
    )


def implicit(row):
    """Partial derivatives of s(t,K), with K held fixed in time derivatives."""
    bits = row[0].bits
    rt = I.point(2, bits).sqrt()
    vals = jets(row)
    field = rate(vals, rt)
    s, K = vals[0], vals[-1]
    a, b = field[0], field[-1]
    c, w = vals[1], vals[2]
    stt = field[1].a * w.a + c.a * field[2].a
    Ktt = a.a * 0 + b.a * vals[3].a + K.a * field[3].a
    if K.da.lo <= 0:
        raise UnverifiedStep("K not increasing")
    inv = K.da.reciprocal()
    r = -b.a * inv
    st = a.a + s.da * r
    sk = s.da * inv
    J = (
        stt
        + 2 * a.da * r
        + s.dda * r.square()
        - sk * (Ktt + 2 * b.da * r + K.dda * r.square())
    )
    B = (a.da + s.dda * r - sk * (b.da + K.dda * r)) * inv
    L = (s.dda - sk * K.dda) * inv.square()
    return st, sk, J, B, L


H_MIN = F("0.13299")
L_MAX = F("0.015")
K_MAX = F("0.05")
WINDOW = (F(11, 20), F(7, 10))
CURVATURE = (F("0.0008"), F("0.0036"))
SLOPE = (F("0.0036"), F("0.005"))


def target(h, bits):
    """The signed height coordinate and mass radius at base length one."""
    r = I.point(F(1, 2) + F(2, 3) * h * h, bits).sqrt()
    return 2 * h * I.point(3 + 4 * h * h, bits).sqrt().reciprocal(), r


def V(s):
    return (
        (1 - s.square()).sqrt().reciprocal() / 2
        + 2 * (1 + 2 * s.square()).sqrt().reciprocal()
    ) * I.point(2, s.bits).sqrt()


def bound(x, lo, hi):
    if not lo < x.lower <= x.upper < hi:
        raise UnverifiedStep(f"Required strict enclosure {lo} < {x} < {hi}")


@dataclass(frozen=True)
class Lobe:
    height: I
    sine: I
    slope: I
    mesh: int
    cells: int

    def critical(self, h):
        """Enclose E_crit by the curvature bounds, for H_MIN <= h < H_1."""
        if not isinstance(h, (F, int)) or not H_MIN <= h < self.height.lower:
            raise ValueError("Need an exact height proved in [H_MIN,H1)")
        value, r = target(h, self.sine.bits)
        D = self.sine - value
        k = I.bounds(0, K_MAX, r.bits)
        curv = I.bounds(*CURVATURE, r.bits)
        for _ in range(18):
            k = (D + curv * k.square() / 2) * self.slope.reciprocal()
        bound(k, 0, K_MAX)
        return k * r.reciprocal()


def certify(mesh=0):
    """Cover all line energies 0 <= ell <= .015, 0 <= t <= .9, then use
    comparison and monotone d to close both infinite tails. See Theorem CF.
    """
    if mesh not in (0, 1):
        raise ValueError("Mesh 0 or 1")
    line, turn, _ = anchor(mesh)
    bits = line.state[0].bits
    s_min, _ = target(H_MIN, bits)
    z = -turn.state[0]
    c = turn.state[1]
    v, T = turn.state[3], turn.state[6]
    w2 = line.state[2].square()
    bound(w2, 0, F(1, 4))
    if not F("0.618") < turn.left - line.right < turn.right - line.left < F("0.619"):
        raise UnverifiedStep("Parabolic turn")
    bound(z - s_min, 0, SLOPE[0] * K_MAX)
    # Minus the derivative of the maximum at K=0, by first variation.
    slope = (
        c
        * (v * T * F(3, 2) - 1)
        * (
            -rate(
                (z, c, I.point(0, bits), v, *turn.state[4:6], I.point(0, bits)),
                I.point(2, bits).sqrt(),
            )[2]
        ).reciprocal()
    )
    bound(slope, *SLOPE)
    v_min = V(s_min)
    cells = 0
    split, div = 2 + mesh, 4 * (mesh + 1)
    for m in range(split):
        path = transport(line, L_MAX * m / split, L_MAX * (m + 1) / split, mesh=mesh)
        size = path[0].width
        i, j = (int(t / size) for t in WINDOW)
        if (i * size, j * size) != WINDOW or len(path) * size != F(9, 10):
            raise UnverifiedStep("Mesh does not cover the indicated times")

        def edge(l, path=path):
            return implicit(path[l - 1].endpoint())[0]

        bound(edge(i), F("0.04"), F(".06"))
        bound(edge(j), F("-.06"), F("-.04"))
        s, _, w, *_ = path[-1].endpoint()
        bound(V(s) - w.square() / 2 - v_min, F(".002"), F(".01"))
        for n, cell in enumerate(path):
            cells += 1
            for k in range(div):
                row = cell.box(F(k, div), F(k + 1, div))
                bound(row[1], F(9, 10), F(11, 10))
                if not i <= n < j:
                    bound(row[0], -F(".151"), F(".151"))
                    if n < i:
                        bound(row[2], F(".04"), F(".51"))
                    else:
                        bound(row[2], -F(".16"), -F(".04"))
                    continue
                bound(row[0], F(".14"), F(".16"))
                # Lower bound in LogRadius.fast. Use a strict inequality
                # on the entire measured window, not nominal states.
                if row[3].lower <= F("2.44"):
                    raise UnverifiedStep("Radial speed below the required margin")
                # The jet variable has dell/dz=1/64.
                bound(row[13] * 64, F("4.2"), F("6.5"))
                st, sk, jtt, jtk, jkk = implicit(row)
                bound(-sk, *SLOPE)
                bound(jtt, -F(".75"), -F(".58"))
                bound(jtk, -F(".009"), F(".009"))
                bound(jkk, CURVATURE[0], F(".0034"))
    bound(s_min, F(".151"), F(".152"))
    if not (
        F("4.2") * L_MAX > K_MAX
        and F(".0034") + F(".009") ** 2 / F(".58") < CURVATURE[1]
    ):
        raise UnverifiedStep("Implicit derivative margin")
    return Lobe(turn.height(), z, slope, mesh, cells)


H_EXAMPLE = F("0.133")
A_EXAMPLE = F(
    "9.399117081689585420996273977016013673111797377214989041246984672983188920418087962"
)
E_EXAMPLE = F(
    "0.05126394983418244385962783945791578320491531457584599612966368995374155953659758522"
)


def crossing_x(path, rounds=226):
    """Log radius, relative to the last radius, of the unique first alignment."""
    brackets = []
    for n, cell in enumerate(path):
        row = cell.box()
        if min(row[6].lo, *(v.lo for v in row[7:10])) <= 0:
            raise UnverifiedStep("Pole chart continuation")
        if not row[2].contains(0):
            continue
        if row[5].hi >= 0 or cell.box(0, 0)[2].lo <= 0 or cell.box(1, 1)[2].hi >= 0:
            raise UnverifiedStep("Line crossing")
        a, b = F(0), F(1)
        for _ in range(rounds):
            c = (a + b) / 2
            u = cell.box(c, c)[2]
            if u.lo > 0:
                a = c
            elif u.hi < 0:
                b = c
            else:
                break
        brackets.append((I.bounds(a, b, cell.bits) + (n - len(path))) * cell.width)
    if len(brackets) != 1:
        raise UnverifiedStep("Expected exactly one alignment")
    return brackets[0]


def close_up(lobe, chart=None, *, amplitude=A_EXAMPLE, energy=E_EXAMPLE):
    """Enclose the transition using three verified EQUAL-energy pole shots.

    All rational proposals, even the center, are checked. The shape of the
    endpoint is an output. No rounded amplitude is assumed to be a solution.
    """
    from . import pole_series as p
    from . import pole_shooting as ps

    a = p.chart(p.system((1, 1, 1), bits=480), 26) if chart is None else chart
    d = a.system
    if d.masses != (1, 1, 1) or d.gravity != 1:
        raise ValueError("Unit masses and gravity")
    q = ((0, 0), (1, 0), (F(1, 2), H_EXAMPLE))
    t = ps.target(d, q, energy)
    bound(t.k, F(".03"), K_MAX)
    if not lobe.critical(H_EXAMPLE).contains(energy):
        raise UnverifiedStep("Proposal outside coarse interval")
    delta = F(1, 10**36)
    L, count, order = ((26, 208, 76), (27, 243, 84))[lobe.mesh]
    s_min, _ = target(H_MIN, d.bits)
    s0, _ = target(H_EXAMPLE, d.bits)
    triples = []
    for step in (-1, 0, 1):
        init = ps.seed(
            a, t, (amplitude + step * delta, 0), L, F(5, 10**6), derivatives=False
        )
        path = gt.integrate_graph(
            *d.graph(), init, F(L, count), count, order, pieces=2, guard_bits=6
        )
        x = crossing_x(path)
        y = path[-1].endpoint()
        if not (init[2].lo > 0 and y[0].lo > 0 > y[2].hi):
            raise UnverifiedStep("Meridian orientation")
        s = ((1 - y[0]) / 2).sqrt()
        if s.lower <= s_min.upper:
            raise UnverifiedStep("Outside lobe")
        triples.append((x, s))
    (a0, S0), (a1, S1), (a2, S2) = triples
    if not (
        a2.upper < a1.lower
        and a1.upper < a0.lower
        and min((S1 - S0).lo, (S1 - S2).lo) > 0
    ):
        raise UnverifiedStep("Three shots do not bracket an interior maximum")
    # d log(ell) / dt has absolute value above 0.75 along this K.
    diameter = F(4, 3) * (a0 - a2).upper
    residual = S1 - s0 + I.bounds(0, F(3, 8) * diameter**2, d.bits)
    # M(K)-target = -M'(xi) * r * (Ecrit-energy).
    Ecrit = energy + residual * (I.bounds(*SLOPE, d.bits) * t.radius).reciprocal()
    return Ecrit, triples, diameter
