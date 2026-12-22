"""Rebuild the small-field coefficient tables and two elimination witnesses.

Run with Python 3.10 or newer. No third-party packages. All 66 inputs are
recalculated by Lean from the recurrence. This script supplies candidate
polynomials and linear combinations only. Its output has no trusted role.
"""

from pathlib import Path
import argparse

P = 31
ORDERS = (8, 9, 10)
CORNERS = (0, 192)

X = (0, 2, 4, 6)
PAIRS = [(i, j) for i in range(4) for j in range(i + 1, 4)]


def inv(n):
    return pow(n, -1, P)


def det(a, b, c):
    return (
        sum(
            a[i] * (b[(i + 1) % 3] * c[(i + 2) % 3] - c[(i + 1) % 3] * b[(i + 2) % 3])
            for i in range(3)
        )
        % P
    )


def volumes(t, m, p, w, N=10):
    """Absolute Cartesian columns. The last has its initial amplitude removed."""
    L = (30 + 4 * t + 8 * t * t) % P
    H = -(27 + 18 * t + 15 * t * t) % P
    masses = [m * (H * x + L * y) % P for x, y in zip((4, 22, 9, 27), (15, 28, 5, 8))]
    lam = m * L % P
    T = (0, 0, 1, t)
    a = [[(x, 0, 0) for x in X], [(q, 2 * (q + p * x) % P, x) for q, x in zip(T, X)]]
    scales = {pair: [1] for pair in PAIRS}
    norm = {pair: [1] for pair in PAIRS}
    wt = [1, 1, w]
    for n in range(1, N - 1):
        acc = [[0, 0, 0] for _ in X]
        for i, j in PAIRS:
            dx = X[j] - X[i]
            y = [[v[j][k] - v[i][k] for k in range(3)] for v in a]
            R, W = norm[i, j], scales[i, j]
            R.append(
                sum(
                    wt[k] * y[q][k] * y[n - q][k]
                    for q in range(n + 1)
                    for k in range(3)
                )
                * inv(dx**2)
                % P
            )
            # Derivative of W=R^(-3/2), with W[0]=1.
            W.append(
                -sum((2 * n + q) * R[q] * W[n - q] for q in range(1, n + 1))
                * inv(2 * n)
                % P
            )
            for k in range(3):
                F = sum(y[n - q][k] * W[q] for q in range(n + 1)) * inv(dx**3) % P
                acc[i][k] += masses[j] * F
                acc[j][k] -= masses[i] * F
        a.append(
            [
                tuple(
                    (f + lam * (1 - (n * (n - 1) // 2)) * a[n][i][k])
                    * inv(n * (n + 1))
                    % P
                    for k, f in enumerate(v)
                )
                for i, v in enumerate(acc)
            ]
        )
    rel = [[[q[i][k] - q[0][k] for i in range(1, 4)] for q in a] for k in range(3)]
    return {
        n: sum(
            det(rel[0][j], rel[1][k], rel[2][n - j - k])
            for j in range(n - 1)
            for k in range(1, n - j)
        )
        % P
        for n in range(3, N + 1)
    }


def site(t, m):
    # Recover pitch and height from the coefficients one order apart.
    p0, p1 = (volumes(t, m, x, 0, 6)[6] for x in (0, 1))
    p = -p0 * inv(p1 - p0) % P
    w0, w1 = (volumes(t, m, p, x, 7)[7] for x in (0, 1))
    w = -w0 * inv(w1 - w0) % P
    f = volumes(t, m, p, w)
    assert all(f[i] == 0 for i in range(3, 8))
    mul = 4 * m * (16 * t + 15) * t * (t - 17) * (t - 2)
    return tuple(f[n] * inv(mul) % P for n in ORDERS)


def solve(a, b, rank=None):
    """Return the solution with free entries zero, for a consistent system."""
    n, r, q = len(a), len(a[0]), len(b[0])
    u = [x + y for x, y in zip(a, b)]
    pivots = []
    for j in range(r):
        i = len(pivots)
        pivot = next((k for k in range(i, n) if u[k][j] % P), None)
        if pivot is None:
            continue
        u[i], u[pivot] = u[pivot], u[i]
        scale = pow(u[i][j], -1, P)
        u[i] = [v * scale % P for v in u[i]]
        for k, row in enumerate(u):
            if k != i and (c := row[j] % P):
                u[k] = [(v - c * w) % P for v, w in zip(row, u[i])]
        pivots.append(j)
        if len(pivots) == n:
            break
    assert len(pivots) == (n if rank is None else rank)
    out = [[0] * q for _ in range(r)]
    for i, j in enumerate(pivots):
        out[j] = u[i][r:]
    for i, x in enumerate(a):
        for k in range(q):
            assert sum(v * row[k] for v, row in zip(x, out)) % P == b[i][k]
    return list(zip(*out))


def interpolate(n):
    dx, dy = 2 * (n - 5), n - 5
    exps = [(i, j) for j in range(dy + 1) for i in range(dx + 1)]
    sites = [(i + 5, j + 1) for i, j in exps]
    a = [[pow(t, i, P) * pow(m, j, P) % P for i, j in exps] for t, m in sites]
    b = [[site(t, m)[n - 8]] for t, m in sites]
    (coef,) = solve(a, b)
    for t in range(5, 16):
        for m in range(1, 7):
            z = sum(w * t**i * m**j for (i, j), w in zip(exps, coef))
            assert z % P == site(t, m)[n - 8]
    return [(i + 16 * j, w) for (i, j), w in zip(exps, coef) if w]


def shifts(n):
    return [i + 16 * j for j in range(13 - (n - 5)) for i in range(16 - 2 * (n - 5))]


def witness(polys):
    rows = []
    for n in ORDERS:
        for step in shifts(n):
            row = [0] * 208
            for k, w in polys[n]:
                assert k % 16 + step % 16 < 16
                row[k + step] = w
            rows.append(row)
    assert len(rows) == 220
    a = [list(c) for c in zip(*rows)]
    b = [[int(j == i) for j in CORNERS] for i in range(208)]
    solutions = solve(a, b, rank=197)
    for k, v in zip(CORNERS, solutions):
        start, words = 0, []
        for n in ORDERS:
            count = len(shifts(n))
            words.append(
                sum(w << (5 * i) for i, w in enumerate(v[start : start + count]))
            )
            start += count
        yield k, words


def module(deps, body):
    return (
        "module\n\n"
        + "".join(f"public import LineEven.{x}\n" for x in deps)
        + """
@[expose] public section
namespace LineEven
noncomputable section
open LineSite (col row)
open LineGrid (eval)
open LineLanes

"""
        + body.strip()
        + "\n\nend\n\nend LineEven\n"
    )


def row_file(i):
    text = "set_option maxRecDepth 6500\nset_option maxHeartbeats 5000000\n\n"
    for j in range(6):
        text += f"private lemma cell{i}_{j} : sample {i} {j} = expected {i} {j} := by decide +kernel\n"
    text += f"\nlemma grid_{i} (j : Fin 6) : sample {i} j = expected {i} j := by\n  fin_cases j\n"
    for j in range(6):
        text += f"  · exact cell{i}_{j}\n"
    return module(["Tables"], text)


def files():
    polys = {n: interpolate(n) for n in ORDERS}
    text = "/-! The index i+16j encodes the monomial t^i m^j. -/\n\n"
    for n, poly in polys.items():
        text += f"def p{n} : Equation := [\n"
        text += ",\n".join(
            "  " + ",".join(f"({k},{w})" for k, w in poly[a : a + 8])
            for a in range(0, len(poly), 8)
        )
        text += "]\n\n"
    text += """def expected (i : Fin 11) (j : Fin 6) :=
  let f:=eval (col i) (row j)
  (f p8,f p9,f p10)
"""
    yield "Tables", module(["Plan"], text)
    for i in range(11):
        yield f"Column{i}", row_file(i)
    text = """lemma grid (i : Fin 11) (j : Fin 6) : sample i j = expected i j := by
  fin_cases i
"""
    text += "".join(f"  · exact grid_{i} j\n" for i in range(11))
    for n, c in zip(ORDERS, ("Prod.fst", "(fun r=>r.2.1)", "(fun r=>r.2.2)")):
        text += f"""
theorem check{n} : Certificate {n} p{n} := by
  refine ⟨by decide,by decide +kernel,?_⟩
  intro i j
  exact congrArg {c} (grid i j)
"""
    yield "All", module([f"Column{i}" for i in range(11)], text)
    text = """/-! The two linear combinations select the left corners of the rectangle.
Each integer encodes one coefficient per permitted shift, five bits apiece. -/

def columns : List Column := [
"""
    text += ",\n".join(
        f"  ({k},[\n" + ",\n".join("    " + str(v) for v in words) + "])"
        for k, words in witness(polys)
    )
    text += "]\n"
    yield "Corners", module(["Tables"], text)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--write", type=Path, help="emit into a new directory instead of comparing"
    )
    args = parser.parse_args()
    root = Path(__file__).resolve().parent / "LineEven"
    if args.write:
        args.write.mkdir()
        root = args.write
    for key, source in files():
        target = root / f"{key}.lean"
        if args.write:
            target.write_bytes(source.encode())
        elif target.read_bytes() != source.encode():
            raise SystemExit(f"Different output for {key}")
    print("14 modules. 66 triples, rank 197 of 220 rows, two corner identities.")


if __name__ == "__main__":
    main()
