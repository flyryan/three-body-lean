"""Check how accurately q must be measured for masses 100q, 41, 59.

Run python3 -B checks/research/impact_farey.py from the repository root.
No external packages. Uses the same certified polynomial as Lean. A second
search takes one mediant at a time. For small caps, directly enumerate all
denominators too. An optional --run compares the exact endpoints and bit
counts with the built Lean implementation, then checks interval witnesses
against a direct scan of all allowed denominators. Python 3.10 or later.
"""
import argparse
import ast
from fractions import Fraction as F
from pathlib import Path
import subprocess
import tempfile


def require(h, context):
    if not h:
        raise ValueError(context)


def load():
    src = Path("ThreeBody/SpaceRarityDiscData.lean").read_text()
    s = src.split("def transition : Place.Strip.Row :=", 1)[1].split("-- end certificate", 1)[0]
    coeff = ast.literal_eval(s.strip())
    require(len(coeff) == 30 and all(type(x) is int for x in coeff), "degree")
    return coeff


def sign(coeff, q):
    """Evaluate the homogeneous polynomial exactly, first coefficient first."""
    n, m = q.numerator, 11*q.denominator
    value, power = 0, 1
    for a in coeff:
        value = value*n + power*a
        power *= m
    require(value != 0, q)
    return 1 if value > 0 else -1


def order(coeff, q):
    return 18 if q > 11 and sign(coeff, q) > 0 else 16


def neighbors(coeff, cap):
    a, b, c, e = 56, 1, 57, 1
    while b+e <= cap:
        if order(coeff, F(a+c, b+e)) == 16:
            a, b = a+c, b+e
        else:
            c, e = a+c, b+e
    return F(a, b), F(c, e)


def exhaustive(coeff, cap):
    low, high = F(56), F(57)
    for k in range(1, cap+1):
        a, b = 56*k, 57*k
        while b > a+1:
            c = (a+b)//2
            if order(coeff, F(c, k)) == 16:
                a = c
            else:
                b = c
        low, high = max(low, F(a, k)), min(high, F(b, k))
    return low, high


def certified(coeff, cap, low, high):
    b, e = low.denominator, high.denominator
    return (max(b, e) <= cap < b+e and (high-low)*b*e == 1
            and order(coeff, low) == 16 and order(coeff, high) == 18)


def check(coeff, cap):
    l, r = neighbors(coeff, cap)
    require(certified(coeff, cap, l, r), (cap, l, r))
    if cap <= 256:
        require((l, r) == exhaustive(coeff, cap), ("direct", cap))
    b, e = l.denominator, r.denominator
    n = (2*b*e).bit_length()
    require(F(1, 2**n) < (r-l)/2 <= F(1, 2**(n-1)), ("cost", cap))
    require(n <= 2*(cap-1).bit_length()+2, ("uniform", cap))
    require(not certified(coeff, cap, r, l), ("swap", cap))
    require(not certified(coeff, b+e, l, r), ("cap", cap))
    require(not certified(coeff, cap, l-1, r), ("shift", cap))
    return (cap, l.numerator, b, r.numerator, e, n)


def intervals():
    """Include negative data, the exact mass floor, endpoints and point sets."""
    tests = [
        (100, F("56.368"), F(e)) for e in ("0.0001", "0.00025", "0.0005")
    ] + [
        (100, F("56.3684"), F("0.0001")),
        (100, F(-10), F(2)), (100, F(59, 100), F(0)), (99, F(59, 100), F(0)),
        (100, F(4904, 87), F(0)), (100, F(1071, 19), F(0)),
        (1, F("56.5"), F("0.5")), (1, F("56.5"), F("0.49999")),
    ]
    for cap in (1, 2, 5, 8, 15, 19, 32, 49, 68, 87, 100, 106):
        for p in map(F, ("0.59", "0.60", "56.368", "56.368253", "56.4", "57")):
            for e in map(F, ("0", "0.0005", "0.01")):
                tests.append((cap, p, e))
    return tests


def scan(coeff, cap, p, e):
    """For each order use the smallest denominator among all feasible fractions."""
    out = {16: 0, 18: 0}
    left, right = max(F(59, 100), p-e), p+e
    for d in range(1, cap+1):
        for n in range(-((-left*d)//1), (right*d)//1+1):
            q = F(n, d)
            k = order(coeff, q)
            if not out[k]:
                out[k] = q.denominator
    return tuple(out.values())


def compare_intervals(coeff, cmd):
    tests = intervals()
    lines = []
    for d, p, e in tests:
        lines.append(f"({d}, {p.numerator}, {p.denominator}, {e.numerator}, {e.denominator})")
    script = """import ThreeBody.SpatialFareyWitness
open ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
def showAnswer (a : Option ℚ) : String :=
  match a with
  | none => "-"
  | some q => s!"{q.num}/{q.den}"
#eval do
  for (d,h,k,i,j) in (TESTS : List (ℕ × ℤ × ℕ × ℕ × ℕ)) do
    let f := witness d (((h:ℤ):ℚ)/(k:ℕ)) (((i:ℕ):ℚ)/(j:ℕ))
    IO.println s!"{showAnswer (f 16)} {showAnswer (f 18)}"
""".replace("TESTS", "["+",\n".join(lines)+"]")
    with tempfile.TemporaryDirectory() as folder:
        src = Path(folder)/"Intervals.lean"
        src.write_text(script)
        proc = subprocess.run(cmd+[str(src)], text=True, capture_output=True)
    if proc.returncode:
        raise ValueError((proc.stdout[:600], proc.stderr[:600]))
    got = [line.split() for line in proc.stdout.splitlines() if line.strip()]
    counts = {}
    for case, answers in zip(tests, got, strict=True):
        cap, p, e = case
        expected = scan(coeff, *case)
        kind = tuple(bool(t) for t in expected)
        counts[kind] = counts.get(kind, 0) + 1
        for k, smallest, answer in zip((16, 18), expected, answers, strict=True):
            if not smallest:
                require(answer == "-", ("infeasible", case, k, answer))
            else:
                q = F(answer)
                require(q.denominator == smallest and q >= F(59, 100)
                        and abs(p-q) <= e and order(coeff, q) == k,
                        ("witness", case, k, smallest, q))
    require(len(counts) == 4, counts)
    print("Lean matched exhaustive search on", len(got), "intervals including all four outcomes")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--run", action="store_true")
    parser.add_argument("--lean", help="lean executable when LEAN_PATH is already set")
    args = parser.parse_args()
    coeff = load()
    require([sign(coeff, q) for q in (F(2, 3), F(1), F(56), F(57))] == [1, -1, -1, 1],
            "second positive root")
    caps = [1, 2, 3, 8, 10, 64, 100, 256, 1000, 10**6, 10**12, 2**32, 2**53, 2**64,
            2**128, 2**256]
    rows = [check(coeff, cap) for cap in caps]
    for row in rows:
        print(*row)
    if args.run:
        code = """import ThreeBody.SpatialFareySolver
open ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
#eval do
  for cap in (CAPS : List ℕ) do
    let z := (solve cap).1
    IO.println s!"{cap} {z.l} {z.u} {z.r} {z.v} {z.bits}"
""".replace("CAPS", str(caps))
        cmd = [args.lean] if args.lean else ["lake", "env", "lean"]
        with tempfile.TemporaryDirectory() as d:
            src = Path(d)/"Check.lean"
            src.write_text(code)
            proc = subprocess.run(cmd+[str(src)], check=True, text=True, capture_output=True)
        got = [tuple(map(int, line.split())) for line in proc.stdout.splitlines() if line.strip()]
        require(got == rows, "Lean disagreement")
        print("Lean matched all", len(rows), "certificates and bit counts")
        compare_intervals(coeff, cmd)
    print("Direct search for 8 caps and", 3*len(rows), "invalid certificates checked")


if __name__ == "__main__":
    main()
