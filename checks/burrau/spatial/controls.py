"""Check the handoff to Lean and try to break the endpoint test.

From the repository root, give both outputs from run.py, signed first.
This tests the interface. It cannot validate the preceding trajectory.
"""

import argparse
import importlib.util
import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[2] / "ThreeBody/SpatialBurrauEarlyEnclosure.lean"
SPEC = importlib.util.spec_from_file_location("spatial_reader", HERE / "run.py")
reader = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = reader
SPEC.loader.exec_module(reader)


def demand(ok, message):
    if not ok:
        raise ValueError(message)


def constants(name):
    body = SOURCE.read_text(encoding="utf-8").split(f"def {name} ", 1)[1]
    return [
        int(s)
        for s in re.findall(r"-?[0-9]+", body.split(":=", 1)[1].split("\n\n", 1)[0])
    ]


def damaged(d):
    for field, multiplier in (
        ("eq", 1),
        ("ev", 1),
        ("min_gap", 0),
        ("t", 100),
        ("spent", 80),
    ):
        yield field, {**d, field: d["scale"] * multiplier}
    for name in ("q", "v"):
        for i in range(4):
            v = d[name].copy()
            v[i] = -v[i]
            yield f"{name}[{i}]", {**d, name: v}


def check(path, bits):
    d = json.loads(path.read_text(encoding="utf-8"))
    reference = json.loads((HERE / f"phase{bits}.json").read_text(encoding="utf-8"))
    demand(d == reference, "different output from the reference")
    demand(d["count"] == 2462 and d["k"] == bits, "wrong run")
    values = {
        "ticks": [d["scale"]],
        "nominal": [d["t"]],
        "smallest": [d["min_gap"]],
        "coordinates": d["q"],
        "speeds": d["v"],
        "signed" if bits == 55 else "plain": [d["spent"], d["eq"], d["ev"]],
    }
    for name, target in values.items():
        demand(
            all(type(x) is int for x in target) and constants(name) == target,
            f"mismatch with the Lean definition {name}",
        )
    demand(d["min_gap"] * 2485 >= d["scale"], "insufficient global bound")
    reader.window(d, False)
    count = 0
    for name, fault in damaged(d):
        try:
            reader.window(fault, False)
        except ArithmeticError:
            count += 1
        else:
            raise ValueError(f"accepted damaged {name}")
    demand(count == 13, "incomplete test")
    print(
        f"PASS {bits}: all 14 integer inputs match Lean, {count} invalid endpoints rejected"
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("signed", type=Path)
    p.add_argument("plain", type=Path)
    args = p.parse_args()
    check(args.signed, 55)
    check(args.plain, 68)
