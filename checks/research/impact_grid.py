"""Cross-check MassGrid.lean with rational point tests and separate searches.

Run python3 -B checks/research/impact_grid.py from the repository root.
Add --run after building the project to compare the CLI, including rejection
of invalid inputs. Uses the same physical polynomials as Lean. This script
does not contribute any premise to the proof.
"""

import argparse
from fractions import Fraction as F
import subprocess

from impact_band import EXAMPLES, TOTAL, endpoints
from impact_order import verify
from impact_twenty import check


DIGITS = 486178721525869792013902539509145792410650450187419814895824
MAX_TOTAL = 10**60


def exhaustive(a, n):
    hits = []
    for j in range(1, n//2+1):
        if 2*j == n:
            order = 16
        else:
            # Independent Bernstein subdivision of the fixed-mass test.
            k = 1 + F(j*(n-j), (n-2*j)**2)
            order = verify(k, 11*n/F(a))[0]
        check(order in (16, 18), (a, n, j, order))
        if order == 18:
            hits.append(j)
    if not hits:
        return None
    check(hits == list(range(hits[0], hits[-1]+1)), ("gap", hits))
    return hits[0], hits[-1]


def cases():
    for a, n in [("2", 2), ("3", 3), ("36.25", 4), ("100", 10),
                 (str(F(1100000*36, 94006)), 36), ("842.49936", 72),
                 (str(F(1170138*73, 100000)), 73), ("1275.45042", 109)]:
        yield a, n, exhaustive(a, n)
    for a, expected in EXAMPLES.items():
        pair = endpoints(a)
        check(pair == expected, (a, pair))
        yield str(a), TOTAL, pair
    # The low-ratio theorem covers this endpoint without an exhaustive scan.
    yield str(MAX_TOTAL), MAX_TOTAL, None


def bound(n):
    p = min(n*DIGITS//MAX_TOTAL + 1, n//2)
    return 1 + (p-1).bit_length() + (n//2-p).bit_length()


def compare(cmd, tests):
    args = [item for a, n, _ in tests for item in (a, str(n))]
    result = subprocess.run(cmd + args, capture_output=True, text=True, check=True)
    lines = result.stdout.splitlines()
    check(len(lines) == 1+len(tests), "wrong number of answers")
    check(lines[0] == "heavy total first last count queries limit", lines[0])
    print(lines[0])
    for (a, n, pair), row in zip(tests, lines[1:]):
        lo, hi = pair if pair else ("-", "-")
        count = hi-lo+1 if pair else 0
        values = row.split()
        check(len(values) == 7, row)
        check(values[:5] == list(map(str, (F(a), n, lo, hi, count))), row)
        queries, limit = map(int, values[5:])
        check(1 <= queries <= limit == bound(n) <= 2*(n.bit_length()-1)+1, row)
        check(queries <= n//2, row)
        if n == TOTAL:
            check(limit == 34, row)
        print(row)


def exclusions(cmd):
    large = str(MAX_TOTAL+1)
    invalid = [([], "example arguments"), (["4"], "expected pairs"),
               (["1", "1"], "lighter total must"), ([large, large], "lighter total must"),
               (["3", "4"], "heavy mass divided"), (["24", "2"], "heavy mass divided"),
               (["-4", "3"], "nonnegative rational"), (["1/0", "4"], "nonnegative rational"),
               (["8", "3.5"], "integer lighter total")]
    for args, message in invalid:
        result = subprocess.run(cmd + args, capture_output=True, text=True)
        check(result.returncode != 0 and message in result.stderr, (args, result.stderr))
    print(len(invalid), "invalid cases rejected")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--run", action="store_true")
    parser.add_argument("--lean", help="path to lean, default via lake env")
    args = parser.parse_args()
    tests = list(cases())
    if args.run:
        lean = [args.lean] if args.lean else ["lake", "env", "lean"]
        cmd = lean + ["--run", "MassGrid.lean"]
        compare(cmd, tests)
        exclusions(cmd)
    else:
        for a, n, pair in tests:
            print(a, n, pair, "query bound", bound(n))


if __name__ == "__main__":
    main()
