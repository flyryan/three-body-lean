"""Reconstruct the five proofs by exact rational power series and reduction.
Use Python 3.10+ with python-flint 0.9.0. No network access required.
This optional calculation is independent of the Lean proof checker.
"""
from ast import literal_eval
from itertools import permutations
from pathlib import Path
import sys

from flint import fmpq, fmpq_mpoly_ctx, nmod_mpoly_ctx

if not __debug__:
    raise ValueError("This test requires Python assertions. Omit -O.")
PACK = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1] / 'LinePack'
X = (0, 2, 3, 6)
mass = (195, 52, 21, 780)
names = ['t', 'p', 'z', 'a', 'b', 'r']
C = fmpq_mpoly_ctx.get(names)
t, p, z, a, b, r = C.gens()   # r = delta, b = shear, z = squared transverse factor
one, zero = t*0+1, t*0
R = nmod_mpoly_ctx.get(names, 67)
T, U, Z, A, B, E = R.gens()   # E is the second scale after setting T=slope*E


def determinant(x, y, w):
    return sum((1 if (j-i) % 3 == 1 else -1)*x[i]*y[j]*w[k]
               for i, j, k in permutations(range(3)))


def series(beta, last):
    # Use all four particles, accumulating the reactions in pairs.
    # Remove translation only in the final volume.
    target = (zero, zero, r, t)
    q = [[[X[i]*one, zero, zero] for i in range(4)],
         [[beta*target[i], p*X[i]+target[i], X[i]*one] for i in range(4)]]
    sq = {(i, j): [one] for i in range(4) for j in range(i)}
    power = {ij: [one] for ij in sq}
    metric = [one, one, z]
    out = {}
    for n in range(1, last-1):
        force = [[zero, zero, zero] for i in range(4)]
        for (i, j), h in sq.items():
            d = X[i]-X[j]
            col = [[row[j][k]-row[i][k] for row in q] for k in range(3)]
            h.append(sum(metric[k]*col[k][l]*col[k][n-l]
                         for l in range(n+1) for k in range(3))/d**2)
            # Inverse-cube multiplier c=h^(-3/2) via 2hc' + 3h'c = 0.
            c = power[i, j]
            c.append(-sum((2*n+l)*h[l]*c[n-l] for l in range(1, n+1))/(2*n))
            for k in range(3):
                f = sum(c[n-l]*col[k][l] for l in range(n+1))/d**3
                force[i][k] += mass[j]*f
                force[j][k] -= mass[i]*f
        q.append([[a*(force[i][k]+4*(2-n*(n-1))*q[n][i][k])/(n*(n+1))
                   for k in range(3)] for i in range(4)])
        x, y, w = [[[row[i][k]-row[0][k] for i in range(1, 4)] for row in q]
                   for k in range(3)]
        out[n+2] = sum(determinant(x[i], y[j], w[n+2-i-j])
                       for i in range(n+1) for j in range(1, n+2-i))
    return out


def reduce(f):
    return R.from_dict({key: int(val.p)*pow(int(val.q), -1, 67) % 67
                        for key, val in f.to_dict().items()})


def plug(f, **args):
    return f.compose(*[args.get(s, v) for s, v in zip(names, R.gens())])


def coeffs(f, *monomials):
    c = tuple(int(f.to_dict().get(next(iter(mon.to_dict())), 0)) for mon in monomials)
    assert f == sum(x*mon for x, mon in zip(c, monomials))
    return c


def binary(f, n):
    return coeffs(f, *(A**(n-k)*E**k for k in range(n+1)))


def table(slope, data):
    text = (PACK / f'Run{slope}.lean').read_text(encoding='utf8')
    src = literal_eval('('+text.split('⟨')[1].split('⟩')[0]+')')
    assert src == data, (slope, src, data)


def audit():
    assert [sum(fmpq((1 if j>i else -1)*mass[j], (X[j]-X[i])**2)
                for j in range(4) if i != j) for i in range(4)] == [37, 21, 13, -11]
    tau = 8-sum(fmpq(mass[i]+mass[j], (X[i]-X[j])**3)
                for i in range(4) for j in range(i))
    low = series(b, 5)
    flat = series(zero, 9)
    half = series(one/2, 9)
    P = 2*half[4]/a
    J = (flat[5]/a).subs({1: 0})
    G = flat[6]/a**2 - (7*tau+37*8)/60*(flat[5]/a)
    assert low[4] == a*b*P
    assert low[5] == a*((1-4*b**2)*J+p*P/4+a*b*(17*8-tau)*P/24)
    assert all(k[0]+k[5] == 3 for k in G.to_dict())
    P, J, G = map(reduce, (P, J, G))
    assert P == 11*(T-14*E)*(T-52*E)
    assert G == 64*(T-10*E)*(T-38*E)*(T-56*E)
    assert P.gcd(J).is_constant() and P.gcd(G).is_constant()
    print('Direction polynomials:', P, J, G)
    for s in (14, 52):
        def row(n):
            v = plug(reduce(half[n]/a), t=s*E)
            assert not v % E**3
            return v/E**3
        q = row(6)
        pivot, c, d = coeffs(q, U, A, E)
        assert pivot
        pitch = -q.subs({1: 0})/pivot
        q = plug(row(7), p=pitch)
        lead, *rest = coeffs(q, Z, A*A, A*E, E*E)
        assert lead
        width = -q.subs({2: 0})/lead
        f, g = (plug(row(n), p=pitch, z=width) for n in (8, 9))
        assert f.gcd(g).is_constant()
        tab = (s, binary(pitch, 1), binary(width, 2), pivot, (c, d),
               lead, tuple(rest), binary(f, 3), binary(g, 4))
        table(s, tab)
        print('Half shear:', tab)
    for s in (10, 38, 56):
        pitch = (-4*J/P.subs({0: s, 5: 1})).subs({0: s, 5: 1})
        c = coeffs(pitch, R.constant(1))[0]
        def row(n):
            v = plug(reduce(flat[n]/a**(2 if n % 2 == 0 else 1)), t=s*E, p=c*E)
            assert not v % E**3
            return v/E**3
        f, g = (coeffs(row(n), A*A, Z, E*E) for n in (7, 8))
        (h, i, j), (l, k, o) = f, g
        inv = pow(h*k-l*i, -1, 67)
        square = (i*o-k*j)*inv % 67
        width = (l*j-h*o)*inv % 67
        last = coeffs(plug(row(9), z=width*E**2), A**4, A*A*E*E, E**4)
        remain = (last[0]*square**2+last[1]*square+last[2]) % 67
        assert remain
        tab = (s, c, width, f, g, last)
        table(s, tab)
        print('Zero shear:', tab, 'square', square, 'residual', remain)
    print('PASS. All 17 coefficient rows match. The two projective tests exclude all five directions.')


if __name__ == '__main__':
    audit()
