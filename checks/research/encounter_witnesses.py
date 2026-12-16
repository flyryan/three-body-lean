#!/usr/bin/env python3
"""Rebuild the Lean witnesses for the 91 choices of twelve readings.

Run python3 -B checks/research/encounter_witnesses.py to compare with the
repository. Supplying an empty output directory writes a fresh set there.
The checked inequalities in Lean do not depend on the inversion algorithm.
"""
from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "docs/data"))
from check_readings import COORDINATES, DYADIC, MONOMIALS, SCALE, inverse, read_rows

NS = "ThreeBody.Recovery.Stored"
LIMITS = [1351, 703, 1142, 1385, 5610, 10323, 1279]


def row(xs):
    def literal(x):
        return f"Int.ofNat {x}" if x >= 0 else f"Int.negSucc {-x-1}"
    return "[" + ",".join(map(literal, xs)) + "]"


def matrix(xs):
    return "[\n    " + ",\n    ".join(map(row, xs)) + "]"


def reading(rows):
    linear = [[r["linear"][j] for r in rows] for j in COORDINATES]
    quad = [[r["quadratic"][j] for r in rows] for j in MONOMIALS]
    e1 = [r["errors"][1] for r in rows]
    e2 = [r["errors"][2] for r in rows]
    tail = [min(v for j, v in r["complex_cubic"] if j <= 20) for r in rows]
    return f"""def readings : Data where
  linear := {matrix(linear)}
  quad := {matrix(quad)}
  e₁ := {row(e1)}
  e₂ := {row(e2)}
  tail := {row(tail)}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem dimensions :
    readings.linear.length = 12 ∧ readings.quad.length = 78 ∧
    (readings.linear ++ readings.quad ++ [readings.e₁, readings.e₂, readings.tail]).all
      (fun b => b.length == 14) = true := by decide +kernel"""


def original(rows):
    names = [f"source{j}" for j in range(len(rows))]
    pieces = []
    for j, r in enumerate(rows):
        tail = min(v for k, v in r["complex_cubic"] if k <= 20)
        pieces.append(f"""def source{j} : Source where
  constant := {r["constant"]}
  linear := {row(r["linear"])}
  quad := {row(r["quadratic"])}
  remainder := {dict(r["real_error"])[16]}
  e₁ := {r["errors"][1]}
  e₂ := {r["errors"][2]}
  tail := {tail}""")
    pieces.append("def original : List Source := [" + ",".join(names) + "]")
    pieces.append("theorem fourteen : original.length = 14 := by decide +kernel")
    return "\n\n".join(pieces)


def witness(rows, u, v):
    keep = [j for j in range(14) if j not in (u, v)]
    a = [[rows[i]["linear"][j] for j in COORDINATES] for i in keep]
    b = []
    for line in inverse(a):
        full = [0] * 14
        for j, val in zip(keep, line, strict=True):
            full[j] = round(SCALE * DYADIC * val)
        b.append(full)
    norm = max(sum(map(abs, line)) for line in b)
    return f"⟨{norm}, {matrix(b)}⟩"


def part(rows, u):
    names = [f"matrix{u}_{v}" for v in range(u + 1, 14)]
    values = ", ".join(names)
    definitions = "\n\n".join(
        f"def {name} : Inverse := {witness(rows, u, v)}"
        for v, name in enumerate(names, u + 1))
    extra = ""
    if u % 2 == 0:
        extra = f"""

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem missing{u // 2} :
    test readings {u} {u+1} (2^25) {LIMITS[u // 2]} (deck{u} {u+1}) = true := by
  decide +kernel"""
    if u == 12:
        extra += """

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem firstSix :
    test readings 12 13 (2^21) 1743 (deck12 13) = true := by
  decide +kernel"""
    return f"""{definitions}

def deck{u} (v : ℕ) : Inverse :=
  entry [{values}] (v-{u+1}) ⟨0,[]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 90000000 in
theorem checked{u} : ∀ v : Fin 14, {u} < v.val →
    both readings {u} v.val (deck{u} v.val) = true := by
  decide +kernel{extra}"""


def source(dep, title, text):
    return f"""module

public import ThreeBody.Reading{dep}

/-! # {title} -/
@[expose] public section
namespace {NS}

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

{text}

end {NS}
"""


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("out", type=Path, nargs="?")
    args = p.parse_args()
    if args.out:
        args.out.mkdir(exist_ok=True, parents=True)
        if any(args.out.iterdir()):
            p.error("choose an empty output directory")

    def emit(name, content):
        rel = f"Reading{name}.lean"
        if args.out:
            (args.out / rel).write_bytes(content.encode())
        elif (ROOT / "ThreeBody" / rel).read_bytes() != content.encode():
            raise ValueError(f"{rel} differs")

    rows = read_rows()
    emit("Source", source("Input", "All fourteen response rows before restriction", original(rows)))
    emit("Data", source("Weights", "Restricted coefficients for twelve variables", reading(rows)))
    for u in reversed(range(13)):
        emit(f"Deck{u}", source("Data", f"Inverse weights when the first omitted reading is {u}",
                                part(rows, u)))
    print(f"Checked sources for {len(list(combinations(range(14), 2)))} selections."
          if not args.out else "Generated the data and 13 groups of inverse matrices.")


if __name__ == "__main__":
    main()
