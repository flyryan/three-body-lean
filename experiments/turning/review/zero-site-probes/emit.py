"""Read back the finite ideal membership certificates in the Lean source."""

import sys
import contextlib
import io
from pathlib import Path

from regular import general, t, h, one, zero, branches
from ideal import main, solve, terms


def emit(k, rows, d=1):
    lines = ["def " + k + " : Proof := ⟨"]
    for j, u in enumerate(rows):
        dd = sorted((i + d * l, c) for i, l, c in terms(u))
        lines.append(
            "  ["
            + ",\n   ".join(
                ",".join(f"({x},{y})" for x, y in dd[i : i + 7])
                for i in range(0, len(dd), 7)
            )
            + ("]," if j != 2 else "]⟩")
        )
    if len(rows) == 2:
        lines.append("  []⟩")
    return "\n".join(lines)


def witnesses():
    yield "Finite", emit("affine", main(), 60)
    yield "Pole", emit("pole", solve((26, 0), general(False, t, one, zero)[:2], one))
    for b in branches:
        for i, j, _ in branches[b]:
            u = solve((0, 14), general(b, one * i, h, one)[:2], h - j)
            key = "unbounded" if b else "site" + str(i % 67)
            yield "Residues", emit(key, u)


def data():
    with contextlib.redirect_stdout(io.StringIO()):
        return list(witnesses())


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[2] / "LineRecast"
    for name, body in data():
        if len(sys.argv) == 2:
            if name == sys.argv[1]:
                print(body + "\n")
            continue
        f = root / (name + ".lean")
        if body not in f.read_text():
            raise AssertionError(name)
        print(name, body.split(" :")[0], body.count("("), "entries match")
