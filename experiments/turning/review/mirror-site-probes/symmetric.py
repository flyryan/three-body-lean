"""Projected equations at the balanced four collinear sites in characteristic 67."""

from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "zero-site-probes"))
import regular as R
from ideal import solve
from flint import nmod_poly
from functools import cache

R.X = (0, 2, 4, 6)
t, h, one, zero = R.t, R.h, R.one, R.zero
P = 67
directions = {0: 59, 1: 3, 2: 4, 35: 14}


def univar(F, i):
    table = F.to_dict()
    assert all(not any(c[:i] + c[i + 1 :]) for c in table)
    return (
        nmod_poly(
            [
                int(table.get(tuple((j if k == i else 0) for k in range(6)), 0))
                for j in range(F.degrees()[i] + 1)
            ],
            P,
        )
        if F
        else nmod_poly([], P)
    )


@cache
def finite():
    return R.general()


def gcd(rows):
    return rows[0].gcd(rows[1]).gcd(rows[2])


if __name__ == "__main__":
    G = finite()
    print("Degrees", [list(f.degrees()[::4]) for f in G])
    for i, m in directions.items():
        grams = [univar(f.subs({0: i}), 4) for f in G]
        g = gcd(grams)
        print("fiber", i, g, g.roots())
        P0, K, J, N, gg = R.eq(R.diagram(False, i * one, m * one, one))
        print("P,K,J,N,G", P0, K, J, N, gg)
    inf = R.general(False, t, one, zero)
    print("infinite", gcd([univar(f, 0) for f in inf]))
    for f in inf:
        print(univar(f, 0).factor())
    target = t * (t - 1) * (t - 2) * (t - 35)
    for power in [8, 12]:
        out = solve((51, 17), G, target**power)
        if out:
            print("witness", power, list(map(len, out)))
            break
