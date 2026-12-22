"""Emit Lean multiplier data for the chart on the mirror line.

All pinning of the roots is via polynomial identities, hence works over
every field of characteristic 67.  Run with --check to test frozen files.
"""

import sys
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here / "review" / "mirror-site-probes"))
from symmetric import R, directions, solve, one, zero, t, univar, finite


def pack(z):
    if isinstance(z, dict):
        coeffs = sorted(z.items())
    else:
        coeffs = [(i, int(c)) for i, c in enumerate(z.coeffs()) if c]
    assert all(0 <= i < 1250 and 0 < c < 67 for i, c in coeffs)
    return (
        "["
        + ",\n   ".join(
            ",".join(f"({i},{c})" for i, c in coeffs[s : s + 7])
            for s in range(0, len(coeffs), 7)
        )
        + "]"
    )


def proof(name, rows):
    return f"def {name} : Proof := ⟨\n  " + ",\n  ".join(pack(f) for f in rows) + "⟩\n"


def generation():
    F = finite()
    assert [tuple(f.degrees()[::4]) for f in F] == [(3, 2), (24, 13), (27, 16)]
    target = (t * (t - 1) * (t - 2) * (t - 35)) ** 8
    m = solve((51, 17), F, target)
    assert m is not None
    assert [len(f) for f in m] == [742, 61, 44]
    for fi, z in zip(F, m):
        assert max(k[0] for k in z.to_dict()) + fi.degrees()[0] < 60
        assert sum(u * v for u, v in zip(m, F)) + fi != target
    rows = [{e[0] + 60 * e[4]: int(v) for e, v in f.to_dict().items()} for f in m]
    data = [proof("eliminator", rows)]

    def pair(x, y, name, r):
        g, u, v = x.xgcd(y)
        assert (
            g == x * u + y * v and g.degree() == 1 and int(g[1]) == 1 and int(g(r)) == 0
        )
        print(name, len(u), len(v), g)
        return proof(name, (u, v, {}))

    for i, q in directions.items():
        x, y = [univar(f.subs({0: i}), 4) for f in F[:2]]
        data.append(pair(x, y, "at" + str(i), q))
    x, y = [univar(f, 0) for f in R.general(False, t, one, zero)[:2]]
    data.append(pair(x, y, "toward", 1))
    return (
        """module

public import LineHinge.Locator

@[expose] public section
namespace LineHinge
noncomputable section
open LineRecast

/-! Polynomial multipliers for the three necessary equations at the
mirror site. The first calculation uses addresses i + 60 j. The remaining
five calculations are univariate. The kernel checks all identities. -/

"""
        + "\n".join(data)
        + """
end

end LineHinge
"""
    )


if __name__ == "__main__":
    out = here / "LineHinge" / "Certificates.lean"
    source = generation()
    if sys.argv[1:] == ["--check"]:
        if out.read_text() != source:
            raise ValueError("multiplier mismatch")
        print("PASS", out)
    elif not sys.argv[1:]:
        if out.exists() and out.read_text() != source:
            raise FileExistsError(str(out))
        out.write_text(source)
    else:
        raise SystemExit("optional argument --check")
