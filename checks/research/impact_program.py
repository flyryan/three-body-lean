"""Cross-check the executable Lean recurrence against exact Newton series.

Run python3 -B checks/research/impact_program.py in a Lean environment with the
project built, or append the prefix "lake env lean" as three arguments to
this command. Requires only the standard library and the adjacent scripts.
"""
from fractions import Fraction as F
from pathlib import Path
import subprocess
import sys

from impact_jets import check, times, dot, jacobi, physical
from impact_ledger import cases


def encode(n, values):
    return " ".join([str(n)] + [f"{x.numerator} {x.denominator}" for x in values])


def dataset():
    base = []
    for i, (m, length, d, position, radius, vel, H) in enumerate(cases()):
        n = 32 if i % 8 == 5 else 24
        x = times(radius, position)
        gravity, bodies = jacobi(m, length, d, x, vel, H, n)
        measured = physical(m, gravity, bodies)
        a,b,c = m
        args = [a*(b+c)/sum(m)*radius**2, b*c/(b+c)*length**2, dot(position,d),
                dot(x,vel)/radius**2, dot(vel,d)/radius, dot(vel,vel)/radius**2,
                9*H/(5*length**2), gravity*sum(m)/radius**3, gravity*a/radius**3,
                (b-c)/(b+c)*length/radius, b*c/(b+c)**2*(length/radius)**2]
        base.append((encode(n,args), measured))
        yield base[-1]
    # Independent sign controls. Reversing the spectator velocity must
    # reverse precisely odd coefficients, through all requested orders.
    for index in (39,54,72,93):
        params, measured = base[index]
        tokens = params.split()
        for j in (7,9):
            tokens[j] = str(-int(tokens[j]))
        check(any(measured[1::2]), "ineffective control")
        yield " ".join(tokens), [(-1)**j * x for j,x in enumerate(measured)]


def main():
    command = sys.argv[1:] or ["lean"]
    driver = Path(__file__).with_name("ImpactRows.lean")
    inputs = list(dataset())
    text = "".join(k+"\n" for k,_ in inputs)
    result = subprocess.run([*command, "-DwarningAsError=true", "--run", str(driver)],
                            text=True, input=text, capture_output=True)
    check(result.returncode == 0, (result.stdout[:500], result.stderr[:500]))
    outputs = result.stdout.strip().splitlines()
    check(len(outputs) == len(inputs), "row count")
    checked = 0
    for i, ((_,expected), line) in enumerate(zip(inputs,outputs)):
        values = list(map(F, line.split()))
        check(len(values) == len(expected), ("coefficient count",i))
        for j,(got,want) in enumerate(zip(values,expected)):
            check(got == want, ("coefficient",i,j,got,want))
            checked += 1
    print(f"Lean: {checked} exact matches in {len(inputs)} rows including four time reversals")
    print("96 original Newton checks, 12 through order 32, the rest through order 24")


if __name__ == "__main__":
    main()
