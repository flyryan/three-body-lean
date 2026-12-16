"""Generate a Bezout witness for the critical polynomial in characteristic 71.

From the root, run python3 -B checks/research/impact_bezout.py.
Only the two lists at the end are used by Lean. Lean verifies their
identity independently by packing the coefficients in base 2^48.
"""

from pathlib import Path
import re


P = 71


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def add(a, b, k=1):
    c = list(a)+[0]*max(0, len(b)-len(a))
    for i, v in enumerate(b):
        c[i] = (c[i]+k*v) % P
    return trim(c)


def mul(a, b):
    c = [0]*(len(a)+len(b))
    for i, v in enumerate(a):
        for j, w in enumerate(b):
            c[i+j] = (c[i+j]+v*w) % P
    return trim(c)


def divide(a, b):
    a = a.copy()
    inv = pow(b[-1], -1, P)
    q = [0]*max(0, len(a)-len(b)+1)
    while len(a) >= len(b):
        i = len(a)-len(b)
        q[i] = a[-1]*inv % P
        a = add(a, [0]*i+b, -q[i])
    return q, a


def witnesses(f):
    df = [i*c % P for i, c in enumerate(f)][1:]
    a, b, s, t = f, df, [], [1]
    while b:
        q, r = divide(a, b)
        a, b = b, r
        s, t = t, add(s, mul(q, t), -1)
    if len(a) != 1:
        raise ValueError("repeated root")
    u = mul(s, [pow(a[0], -1, P)])
    v, r = divide(add([1], mul(u, df), -1), f)
    if r or add(mul(u, df), mul(v, f)) != [1]:
        raise ValueError("bad Bezout identity")
    return u, v


def main():
    source = Path("ThreeBody/SpatialCriticalResidues.lean").read_text()
    row = re.search(r"def full : Row := \[([0-9,\s]+)\]", source)
    f = [int(i) for i in row[1].split(",")]
    for key, a in zip(("partner", "multiple"), witnesses(f)):
        print(f"def {key} : Row := [")
        print(",\n".join("  "+",".join(map(str, a[i:i+25])) for i in range(0, len(a), 25))+"]")
        print()


if __name__ == "__main__":
    main()
