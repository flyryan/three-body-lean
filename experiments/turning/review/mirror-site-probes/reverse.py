"""Check reversed positions against raw differences, then test both charts."""

from fractions import Fraction as Q
from itertools import product


def raw(u, origin, p, d, t):
    return (origin, origin + 2 * p, origin + u * p + d, origin + (u + 2) * p + t)


def recover(u, r):
    o = r[0]
    a = (r[1] - o) / 2
    return a, r[2] - o - u * a, r[3] - o - (u + 2) * a


def val(x, p):
    if x == 0:
        return 10**6
    n, d = x.numerator, x.denominator
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    while d % p == 0:
        d //= p
        k -= 1
    return k


def over(x, p):
    return x.numerator * pow(x.denominator, -1, p) % p


def check():
    solves = poles = both = wrong = rejections = singular = 0
    for prime in [31, 67]:
        for u, p, d, t in product(
            [Q(4), 4 + Q(prime, 11), 4 + Q(prime**2, 37)],
            [Q(-1), Q(2, 5), Q(0)],
            [Q(1), Q(-3), Q(prime), Q(-(prime**2)), Q(1, prime)],
            [Q(0), Q(-7), Q(1), Q(2), Q(3), Q(1, prime), Q(-2, prime**2), Q(prime)],
        ):
            o = Q(37, 11)
            r = raw(u, o, p, d, t)
            q, e, f = recover(u, r[::-1])
            assert q == -p + (d - t) / 2
            assert (e, f) == (((u - 2) * t - u * d) / 2, (u * t - (u + 2) * d) / 2)
            assert raw(u, r[-1], q, e, f) == r[::-1]
            assert recover(u, raw(u, r[-1], q, e, f)[::-1]) == (p, d, t)
            solves += 1
            if e == 0:
                assert val(t / d, prime) >= 0 and f
                singular += 1
            if val(t / d, prime) < 0:
                assert e and val(f / e, prime) >= 0 and over(f / e, prime) == 2
                poles += 1
            if e and val(f / e, prime) >= 0 and val(t / d, prime) >= 0:
                both += 1
            for q0, e0, f0 in [
                (-p, e, f),
                (q, e, -f),
                (q, -e, f),
                (q, f, e),
                (q, e, (u * t - u * d) / 2),
            ]:
                if (q0, e0, f0) != (q, e, f):
                    wrong += 1
                    assert raw(u, r[-1], q0, e0, f0) != r[::-1]
                    rejections += 1

        # Every projective input, including the pole of the reversed chart.
        def reverse(j):
            if j == prime:
                return 2
            if j == 2:
                return prime
            return (2 * j - 3) * pow(j - 2, -1, prime) % prime

        for j in range(prime + 1):
            k = reverse(j)
            assert reverse(k) == j and min(j, k) < prime
            assert (j == k) == (j in (1, 3))
    assert poles and both and singular
    print(
        "reversals",
        solves,
        "poles",
        poles,
        "both regular",
        both,
        "zero reversed first coefficient",
        singular,
    )
    print(
        "wrong reconstructions rejected",
        rejections,
        "of",
        wrong,
        "projective directions",
        31 + 67 + 2,
    )


if __name__ == "__main__":
    check()
