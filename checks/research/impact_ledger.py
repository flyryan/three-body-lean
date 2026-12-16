"""Independent Newtonian tests for the 21 inertia coefficients through order 20.

Run with python3 -B checks/research/impact_ledger.py. Requires impact_jets.py beside
this file and the corresponding ThreeBody sources, standard library only.

Read the *actual* scalar formulas from the Lean source using a small grammar
for polynomial arithmetic. The numerical oracle instead solves the two
Jacobi vector recurrences, verifies all three Cartesian Newton equations,
mass centering and angular momentum, then reads inertia from the positions.
This tests signs, normalizations and coefficients. It is not used by Lean.
"""
from fractions import Fraction as F
from pathlib import Path
from random import Random
import re

from impact_jets import check, dot, jacobi, physical, times, cross


def sources():
    for directory in Path(__file__).resolve().parents:
        root = directory / "ThreeBody"
        if (root / "SpaceFlyoutCoulombImpactRowInput.lean").is_file():
            return root
    raise FileNotFoundError("ThreeBody/SpaceFlyoutCoulombImpactRowInput.lean")


def body(text, name):
    match = re.search(r"^def (?:Data\.)?" + re.escape(name)
                      + r" [^\n]*?:=(.*(?:\n[ \t]+[^\n]*)*)", text, re.M)
    if not match:
        raise KeyError(name)
    return match.group(1).strip()


class Parser:
    """The formulas use no general Lean syntax or external code."""
    def __init__(self, text, defs, args):
        compact = text.replace("b.", "")
        self.tokens = re.findall(r"\w+|[^\s]", compact)
        self.i, self.defs, self.args = 0, defs, args

    def peek(self):
        return self.tokens[self.i] if self.i < len(self.tokens) else ""

    def take(self):
        token = self.tokens[self.i]
        self.i += 1
        return token

    def atom(self):
        token = self.take()
        if token == "(":
            result = self.expr()
            check(self.take() == ")", "unclosed expression")
            return result
        if token in self.defs:
            params, code = self.defs[token]
            return ("call", params, code, [self.atom() for _ in params])
        if token in self.args:
            return ("arg", token)
        check(token.isascii() and token.isdigit(), ("unexpected term", token))
        return ("constant", int(token))

    def power(self):
        if self.peek() == "-":
            self.take()
            return ("neg", self.power())
        value = self.atom()
        if self.peek() == "^":
            self.take()
            n = int(self.take())
            check(0 <= n <= 32, ("unexpected exponent", n))
            value = ("pow", value, n)
        return value

    def product(self):
        result = self.power()
        while self.peek() in ("*", "/"):
            op = self.take()
            result = (op, result, self.power())
        return result

    def expr(self):
        result = self.product()
        while self.peek() in ("+", "-"):
            op = self.take()
            result = (op, result, self.product())
        return result

    def parse(self):
        result = self.expr()
        check(self.i == len(self.tokens), self.tokens[self.i:])
        return result


def value(tree, env, literal=F):
    op, x, *rest = tree
    if op == "arg":
        return env[x]
    if op == "constant":
        return literal(x)
    if op == "call":
        local = {k: value(y, env, literal) for k, y in zip(x, rest[1])}
        return value(rest[0], local, literal)
    a = value(x, env, literal)
    if op == "neg":
        return -a
    if op == "pow":
        return a ** rest[0]
    b = value(rest[0], env, literal)
    if op == "+":
        return a+b
    if op == "-":
        return a-b
    if op == "*":
        return a*b
    if op == "/":
        return a/b
    raise KeyError(op)


def formulas():
    prefix = "SpaceFlyoutCoulombImpact"
    root = sources()

    def source(suffix):
        return (root / (prefix + suffix + ".lean")).read_text(encoding="utf-8")

    defs = {}
    for module, entries in [
        ("Harmonics", {"L2": "zS", "L3": "zS", "L4": "zS"}),
        ("RowReadings", {"second": "hz", "third": "hwz", "fourth": "hwrz"}),
        ("RowResponse", {"shift₂": "zpy", "shift₃": "zpy", "shift₄": "zpy",
                         "response": "Λzpyahwr"})]:
        text = source(module)
        for name, params in entries.items():
            declared = " ".join(params)
            check("def " + name + " (" + declared + " : ℝ)" in text, name)
            defs[name] = (params, Parser(body(text, name), defs, params).parse())
    leaves = ("Input", "Middle", "Shape18", "Shape19", "Shape20")
    rows = "\n".join(source("Row"+leaf) for leaf in leaves)
    return [Parser(body(rows, "c"+str(n)), defs, "IΛzpyVaghwr").parse()
            for n in range(21)]


def unit(a, b, c):
    denominator = F(a*a+b*b+c*c)
    return ((c*c-a*a-b*b)/denominator, (2*a*c)/denominator, (2*b*c)/denominator)


def cases():
    rng = Random(729518)
    ex, ey, ez = (F(1),F(0),F(0)), (F(0),F(1),F(0)), (F(0),F(0),F(1))
    for d in (ex, ey, times(-1,ex), unit(1,2,3)):
        for masses in ((3,4,5), (1,1,1), (7,9,2)):
            for h, vel in ((F(0), times(0,ex)), (F(-3,4), ez), (F(2), ex)):
                yield tuple(map(F, masses)), F(2), d, ex, F(3,2), vel, h

    def number(small, large):
        return F(rng.randint(small, large), rng.randint(1, 6))

    def direction():
        return unit(rng.randint(-6,6), rng.randint(-5,5), rng.randint(1,8))

    for j in range(60):
        a,b,c = [number(1,15) for _ in range(3)]
        if j % 6 == 0:
            c = b
        length, radius = number(1,6), number(1,9)
        d, position = direction(), direction()
        velocity = tuple(number(-7,7) for _ in range(3))
        yield (a,b,c), length, d, position, radius, velocity, number(-5,5)


def main():
    rows = formulas()
    varying = set()
    controls = set()
    spatial = 0
    for i, (m, length, d, position, radius, vel, H) in enumerate(cases(), 1):
        x = times(radius, position)
        gravity, bodies = jacobi(m, length, d, x, vel, H, 20)
        observed = physical(m, gravity, bodies)
        check(all(isinstance(t, F) for t in observed), "lost exact arithmetic")
        a,b,c = m
        if dot(vel,cross(x,d)):
            spatial += 1
        env = dict(I=a*(b+c)/sum(m)*radius**2, Λ=b*c/(b+c)*length**2,
                   z=dot(position,d), p=dot(x,vel)/radius**2, y=dot(vel,d)/radius,
                   V=dot(vel,vel)/radius**2, a=9*H/(5*length**2),
                   g=gravity*sum(m)/radius**3, h=gravity*a/radius**3,
                   w=(b-c)/(b+c)*length/radius, r=b*c/(b+c)**2*(length/radius)**2)
        for n, expression in enumerate(rows):
            estimate = value(expression, env)
            check(estimate == observed[n], ("row mismatch", i,n,estimate,observed[n]))
            if estimate:
                varying.add(n)
            check(value(expression, dict(env, z=-env["z"], y=-env["y"], w=-env["w"]))
                  == estimate, ("reversed inner pair", i,n))
        # Negative controls. The same measured series must expose a sign error
        # in the unequal-mass shift, a reversed velocity projection, or a
        # factor of two in a positive scalar. Exercise every input.
        for field in ("w","y","p","z","a","h","g","V","r","I","Λ"):
            damaged = dict(env, **{field: 2*env[field] if field in ("h","g","V","r","I","Λ")
                                  else -env[field]})
            if any(value(expr, damaged) != measured
                   for expr,measured in zip(rows, observed)):
                controls.add(field)
    check(varying == set(range(21))-{1,2,5,7,11}, varying)
    check(controls == set("IΛzpyVaghwr"), controls)
    print(f"{i} exact Cartesian fixtures ({spatial} with nonzero scalar triple product)")
    print(f"{i*len(rows)} inertia coefficients and {i*len(rows)} relabelled comparisons passed")
    print(f"All {len(controls)} single-input controls detected, all 16 nontrivial orders exercised")


if __name__ == "__main__":
    main()
