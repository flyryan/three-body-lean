"""A rational three-body clock, a snapshot and a visit test.

Proof and units are in docs/drafts/clock_experiment.md. This certificate is
for a bound pair with an outgoing third mass. No two-body substitution,
Monte Carlo sampling, or decision on a rounded initial velocity is used.
Body order is exterior, light inner, heavy inner. All arithmetic is exact.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from math import prod

from .real_bounds import pi
from .validated_three_body import UnverifiedStep


def require(ok, why):
    if not ok:
        raise UnverifiedStep(why)


@dataclass(frozen=True)
class Launch:
    scale: int
    spread: int
    turns: int
    mass: tuple
    low: tuple
    high: tuple

    @property
    def rate(self):
        return F(self.scale**3, 11)

    @property
    def length(self):
        return F(11, self.scale**2)

    @property
    def pi(self):
        return pi(6 * self.scale.bit_length() + 32)

    @property
    def reference_time(self):
        return 2 * self.pi.lower * self.turns / self.rate


def launch(spread, *, bits=192, inner=1, padding=1):
    """Independent uniform intervals in (q0,q1,q2,v0,v1,v2), two axes each.

    The last component has the uniform parameter s in [-1/2,spread-1/2].
    padding controls the radii of the other eleven intervals. The phase
    certificate must still be checked on the resulting box.
    """
    if not all(isinstance(k, int) for k in (spread, bits, inner, padding)):
        raise TypeError("Use integer settings")
    if not (spread > 0 and bits >= 8 and 0 < inner < 11 and padding >= 0):
        raise ValueError("Invalid launch parameters")
    L = 1 << bits
    a, b = inner, 11 - inner
    u = F(11, L * L)
    j0 = F(L**3, 33)
    k0 = spread * (j0 // spread)
    if k0 <= 0:
        raise ValueError("Clock scale too small")
    # center = (0,0), drift = (1,0) at s=0
    q = (F(0), F(11, 12), -u * F(b, 11), F(-1, 12), u * F(a, 11), F(-1, 12))
    p = (
        F(1),
        F(11 * L, 6),
        F(1),
        -L * (F(1, 6) + F(b, 11)),
        F(1),
        L * (F(a, 11) - F(1, 6)),
    )
    pad = F(padding, L**10)
    low = tuple(t - pad for t in (q + p)[:-1]) + (
        p[-1] - F((2 * spread - 1) * L, 6 * k0),
    )
    high = tuple(t + pad for t in (q + p)[:-1]) + (p[-1] + F(L, 6 * k0),)
    return Launch(L, spread, k0, (1, a, b), low, high)


@dataclass(frozen=True)
class Clock:
    box: Launch
    tidal: F
    angular_error: F
    radial_error: F
    position_error: F
    center_error: F
    min_gap: F

    @property
    def autonomous_width(self):
        return 1 / self.box.rate**2

    @property
    def read_error(self):
        return self.position_error + 3 * self.box.rate * (
            self.center_error + self.autonomous_width
        )


def certify(box):
    """Verify the differential inequalities for all times 0 through 3."""
    L = box.scale
    a, b = box.mass[1:]
    N = box.turns
    require(
        isinstance(L, int)
        and isinstance(N, int)
        and N > 0
        and L > 0
        and isinstance(box.spread, int)
        and box.spread > 0,
        "Invalid scale",
    )
    require(
        len(box.low) == len(box.high) == 12
        and all(isinstance(q, (int, F)) for q in box.low + box.high),
        "Use 12 rational intervals",
    )
    require(all(x <= y for x, y in zip(box.low, box.high)), "Reversed interval")
    require(
        box.mass == (1, a, b)
        and a > 0
        and b > 0
        and a + b == 11
        and isinstance(a, int)
        and isinstance(b, int),
        "Mass convention",
    )

    def combination(indices, factors):
        vals = [
            (box.low[i] * F(v), box.high[i] * F(v))
            for i, v in zip(indices, factors, strict=True)
        ]
        return sum(map(min, vals)), sum(map(max, vals))

    def dev(i, weights, c):
        x, y = combination((i, i + 2, i + 4), weights)
        return max(abs(x - c), abs(y - c))

    inn = (0, -1, 1)
    ext = (1, -F(a, 11), -F(b, 11))
    cm = (F(1, 12), F(a, 12), F(b, 12))
    H = box.rate
    D = 1 / box.length
    require(D >= 1000, "The exterior body is too near in inner units")
    require(
        dev(1, ext, 1) * D <= D / 4 and dev(7, ext, 2 * L) <= F(L, 4),
        "Need outward transverse separation and speed",
    )
    cx = dev(0, cm, 0) + 3 * dev(6, cm, 1)
    require(cx < F(1, 100) and dev(6, cm, 1) < F(1, 4), "Center clock")
    lo, hi = combination((7, 9, 11), inn)
    # s increases while the last velocity component decreases.
    qerr = (dev(0, inn, box.length) + dev(1, inn, 0)) * D
    verr = (
        dev(6, inn, 0)
        + max(
            abs(lo - L * (1 - F(2 * box.spread - 1, 6 * N))),
            abs(hi - L * (1 + F(1, 6 * N))),
        )
    ) / L
    require(
        box.high[-1] - box.low[-1] == F(L * box.spread, 3 * N),
        "Last velocity must have the prescribed width",
    )
    e = max(qerr, verr)
    u = F(box.spread, 3 * N)
    F0 = 5 / D**2
    W = 4 * e + 2 * F0
    d = u + W
    A = 16 * (u + e) + 18 * F0
    require(max(d, A) <= F(1, 100), "Eccentricity or spin too far from circular")
    radial = max((1 + d) ** 2 / (1 - A) - 1, 1 - (1 - d) ** 2 / (1 + A))
    B = 4 * (d + A)
    J = 3 * W + 7 * d * d + 8 * d * A + 2 * A * A
    angle = 2 * e + 3 * H * J + 2 * (2 * A + 18 * F0 + 3 * H * B * A)
    error = angle + radial + 2 * H * box.pi.width
    require(radial < F(1, 2) and error < F(1, 8), "Phase too uncertain")
    return Clock(box, F0, angle, radial, error, cx, box.length * (1 - radial))


def snapshot(clock):
    """Probability that x1 > abs(x2) under a normalized quadratic weight.

    A single polynomial moment sum over all revolutions, even for spread
    in excess of a machine word.
    """
    M = clock.box.spread
    require(2 < clock.box.reference_time < 3, "Snapshot outside planned interval")
    a = F(1, 8)
    s1 = M * (M - 1) // 2
    s2 = M * (M - 1) * (2 * M - 1) // 6
    base = F(3, 4 * M) * (
        2 * a * M + (2 * a * (s2 + s1 + F(M, 4)) + 2 * M * a**3 / 3) / M**2
    )
    radius = 6 * clock.position_error
    return base - radius, base + radius


def observation_times(box, forbidden):
    """Make a list of times. No assignments are counted by this operation."""
    N = box.turns
    numbers = {F(N)}
    for p, r in forbidden:
        if p < 3 or not 0 <= r < p or N % p:
            raise ValueError(
                "Need an odd-prime product dividing the turn count and an in-range residue"
            )
        numbers.add(N + F(N - r, p))
    return tuple(2 * box.pi.lower * t / box.rate for t in sorted(numbers))


@dataclass(frozen=True)
class Readings:
    times: tuple
    radius2: tuple
    weight: F

    def target(self, center, x2):
        """Value of the autonomous polynomial, in scaled coordinates.

        x2 is squared distance of the inner difference from (1,0).
        The event is that the polynomial is ever negative (or ever 0).
        """
        factors = [(center - t) ** 2 for t in self.times]
        B = [(1 if i else -1) * (x2 - r) for i, r in enumerate(self.radius2)]
        if 0 in factors:
            i = factors.index(0)
            return self.weight * B[i] * prod(factors[:i] + factors[i + 1 :])
        return prod(factors) * (
            1 + self.weight * sum(v / q for v, q in zip(B, factors))
        )


def readings(clock, times):
    sigma = F(1, clock.box.spread**3)
    thresholds = ((2 * clock.box.pi.lower * sigma) ** 2,) + (sigma,) * (len(times) - 1)
    return Readings(
        times, thresholds, clock.autonomous_width**2 / (100 * (1 + len(times)))
    )


@dataclass(frozen=True)
class Avoidance:
    lower: F
    upper: F
    pockets: tuple
    tested: int
    sigma: F
    spread: int

    def decode(self, bits):
        """Recover the integer from an outward dyadic probability interval."""
        if not isinstance(bits, int) or bits < 1:
            raise ValueError("Positive bit precision required")
        unit = 1 << bits
        lo = F(self.lower * unit // 1, unit)
        hi = F(-((-self.upper * unit) // 1), unit)
        a = lo * self.spread / (2 * self.sigma)
        b = hi * self.spread / (2 * self.sigma)
        k = round((a + b) / 2)
        require(
            a > k - F(1, 2) and b < k + F(1, 2), "Count unresolved at this precision"
        )
        return k, lo, hi


def avoid(clock, obs):
    """Enclose the no-visit probability using only the physical observation.

    This finite verification deliberately examines every candidate interval.
    Its cost can be exponential in the description length. It never asks for
    the originating formula or the primes used to choose the times.
    """
    box = clock.box
    times = obs.times
    M = box.spread
    delta = clock.autonomous_width
    require(
        obs == readings(clock, times) and all(isinstance(t, F) for t in times),
        "Unexpected probe radii or weights",
    )
    require(
        times
        and times[0] == box.reference_time
        and 2 < times[0]
        and times[-1] < F(29, 10),
        "Observation window",
    )
    require(
        all(t - s > 3 * delta for s, t in zip(times, times[1:])),
        "Probe neighborhoods overlap",
    )
    a, b = box.pi.lower, box.pi.upper
    S = F(1, M**3)
    inner = S - S * S
    outer = S + S * S
    err = clock.read_error
    require(0 < inner < outer < F(1, 2) and 2 * b * S < 1, "Need narrower time filter")
    require(
        2 * b * inner + err < 2 * a * S
        and 2 * (a * outer - (a * outer) ** 3 / 6) - err > 2 * a * S,
        "Clock cannot resolve the reference test",
    )
    require((35 * outer + err) ** 2 < S, "Clock cannot resolve close probes")
    width = 4 * (F(1, 2 * M) - 2 * outer) - err
    require(width > 0 and width * width > S, "Clock cannot resolve distant probes")
    rows = []
    for t in times[1:]:
        rate = t / box.reference_time
        require(1 < rate < 2, "Rate bound")
        rows.append((rate.numerator, rate.denominator))
    checks = 0
    passed = []
    for k in range(M):
        for p, q in rows:
            checks += 1
            j = (p * (box.turns + k)) % q
            j = min(j, q - j)
            if j * outer.denominator <= 3 * outer.numerator * q:
                break
            require(2 * M * j >= q, "Intermediate phase needs a sharper test")
        else:
            passed.append(k)
    return Avoidance(
        2 * inner * len(passed) / M,
        2 * outer * len(passed) / M,
        tuple(passed),
        checks,
        S,
        M,
    )


def encode(primes, clauses):
    """Translate numbered literals (+i or -i) to forbidden remainders."""
    from math import isqrt

    if len(set(primes)) != len(primes) or any(
        p < 3 or any(p % k == 0 for k in range(2, isqrt(p) + 1)) for p in primes
    ):
        raise ValueError("Use distinct odd primes")
    forbidden = {(p, r) for p in primes for r in range(2, p)}
    for clause in clauses:
        if not 1 <= len(clause) <= 3 or any(
            not 1 <= abs(i) <= len(primes) for i in clause
        ):
            raise ValueError("Use 1 to 3 nonzero signed variable numbers")
        if any(-i in clause for i in clause):
            continue
        P, r = 1, 0
        for i in sorted(set(clause)):
            p = primes[abs(i) - 1]
            right = int(i < 0)
            r += P * (((right - r) * pow(P, -1, p)) % p)
            P *= p
        forbidden.add((P, r))
    return tuple(sorted(forbidden))


def relative_position(clock, t, s, bits=256):
    """Enclose the two inner difference components in inner length units.

    s selects the uncertain velocity coordinate. The result includes all
    eleven other independent input errors. No period iteration is needed.
    """
    from math import factorial

    from .validated_three_body import Interval as I

    if (
        not isinstance(t, (int, F))
        or not isinstance(s, (int, F))
        or not isinstance(bits, int)
        or bits < 32
    ):
        raise TypeError(
            "Rational time and parameter and integer precision >= 32 required"
        )
    box = clock.box
    if not 0 <= t <= 3 or not -F(1, 2) <= s <= box.spread - F(1, 2):
        raise ValueError("Observation outside the certified domain")
    cycles = box.rate * t * (1 + F(s, box.turns)) / (2 * box.pi.lower)
    arg = 2 * pi(bits) * (cycles - round(cycles))
    minus_square = -arg.square()

    def term(odd):
        n = max(24, bits // 3)
        degree = 2 * n + odd
        rem = F(4**degree, factorial(degree))
        poly = I.point(1, bits)
        for j in reversed(range(1, n)):
            k = 2 * j + odd
            poly = 1 + minus_square * poly * F(1, k * (k - 1))
        err = clock.position_error + rem
        return (arg * poly if odd else poly) + I.bounds(-err, err, bits)

    return term(0), term(1)


def endpoint_weight(clock, terms=208):
    """Snapshot with density 1/(2 sqrt(M(s+1/2))) and M a power of two.

    The integrable singularity is at the left endpoint. Charge all truncation
    errors including cancellation across the two sets of shifted powers.
    """
    from math import comb

    from .validated_three_body import Interval as I

    M = clock.box.spread
    b = M.bit_length() - 1
    require(
        1 << b == M and 2 < clock.box.reference_time < 3,
        "Use a power of two with a valid reference time",
    )
    if type(terms) is not int or not 4 <= terms <= 2048:
        raise ValueError("Use 4 to 2048 terms")
    bits = terms + b + 32

    def root(z):
        return I.point(z, bits).sqrt()

    total = root(F(5, 8 * M)) - root(F(3, 8 * M))
    # Difference of moments of two arithmetic progressions, length 2^j.
    n = range(1, terms + 1)
    moments = [5**i - 3**i for i in range(terms + 1)]
    weights = [0] + [2 * (comb(2 * i - 2, i - 1) // i) for i in n]
    pascal = [[comb(i, k) for k in range(i)] for i in range(terms + 1)]
    for j in range(b):
        a = sum((weights[i] * moments[i]) << ((j + 6) * (terms - i)) for i in n)
        total += root(F(2 << j, M)) * F(a, 1 << ((j + 6) * terms))
        if j + 1 == b:
            break
        # Descend so entries below i still belong to the preceding block.
        for i in reversed(n):
            moments[i] = 2 * moments[i] + sum(
                (factor * moments[k]) << ((j + 3) * (i - k))
                for k, factor in enumerate(pascal[i])
                if k
            )
    tail = F(2 * M, 1 << terms)
    # For E < 1/8 every ambiguous arc has s+1/2 >= 1/4.
    shift = 4 * clock.position_error * root(M).upper
    return total.lower - tail - shift, total.upper + tail + shift
