"""Cross-check both modes of MassOrder.lean and reject malformed data.

Run from the project root after building ThreeBody.SpatialMassInputsExamples.
This tests the command-line interface. The Lean theorems prove correctness
of the mathematical functions on exact inputs.
"""
from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import permutations
from subprocess import run


def expect(test, details):
    if not test:
        raise ValueError(details)


def cases():
    # The two irrational splits use squared differences in [1/31, 5/153].
    fixed = [
        ("1/2", "0", 16), ("1", "0", 16), ("0.75", "1/4", 16),
        ("11", "4/25", 16), ("1000000", "0", 16),
        ("70", "1/31", 18), ("70", "81/2500", 18),
        ("275/4", "5/153", 18), ("220/3", "1/31", 18),
        ("68.75", "81/2500", 18),
    ]
    raw = []
    for triple, expected in [((3, 4, 5), 16), ((7000, 41, 59), 18),
                             ((1000000, 1, 1), 16), ((2, 2, 1), 16)]:
        raw.extend((*p, expected) for p in sorted(set(permutations(triple))))
    raw.extend([("0.41", "70.0", "59/100", 18),
                ("4.1", "5.9", "700", 18), ("2/3", "1/2", "1/3", 16)])
    for a, b, c, n in raw:
        x, y, h = sorted(map(F, (a, b, c)))
        fixed.append((str(h/(x+y)), str(((x-y)/(x+y))**2), n))
    return raw, fixed


def main():
    p = ArgumentParser()
    p.add_argument("--lean", help="Lean executable with LEAN_PATH already set")
    args = p.parse_args()
    cmd = ([args.lean] if args.lean else ["lake", "env", "lean"]) + [
        "--run", "MassOrder.lean"]
    raw, fixed = cases()
    for prefix, rows in [([], raw), (["--ratios"], fixed)]:
        inputs = [str(x) for row in rows for x in row[:-1]]
        wanted = [[F(x) for x in row] for row in rows]
        result = run(cmd + prefix + inputs, capture_output=True, text=True)
        expect(result.returncode == 0, result.stderr + result.stdout)
        got = [[F(x) for x in row.split()] for row in result.stdout.splitlines()]
        expect(got == wanted, (got, wanted))
    bad = [
        ("--ratios 0.5 1/10000", "infeasible ratios"),
        ("--ratios 1 1", "infeasible ratios"),
        ("--ratios 1/3 0", "infeasible ratios"),
        ("--ratios 1", "expected pairs"),
        ("--ratios 70 1/0", "expected an integer"),
        ("1 0 2", "masses must be positive"),
        ("3 4 5 6", "expected complete triples"),
        ("2 -1 1", "expected an integer"),
    ]
    for text, message in bad:
        result = run(cmd + text.split(), capture_output=True, text=True)
        expect(result.returncode != 0 and message in result.stdout + result.stderr,
               (text, result.returncode, result.stderr, result.stdout))
    print(f"Passed {len(raw)} triples, {len(fixed)} ratio pairs and {len(bad)} invalid inputs.")


if __name__ == "__main__":
    main()
