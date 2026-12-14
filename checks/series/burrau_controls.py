"""Recheck the first block after changing individual assumptions.

Use burrau_kernel.py --smoke, or a right_triangle.py run with --right. Work with a
temporary copy, leaving the proof and the two step files untouched.
"""

import argparse
import os
import shutil
import tempfile
from pathlib import Path

from burrau_kernel import check_module

# Input box, output box, and candidate step. Lean must prove the unmodified
# link and disprove every one of these specific changes.
CASES = {
    "different_start": ("{ release with time := 1 }", "goalBox", "g0000"),
    "large_input_error": ("{ release with eq := 1 }", "goalBox", "g0000"),
    "wrong_end_time": ("release", "{ goalBox with time := 0 }", "g0000"),
    "missing_output_error": ("release", "{ goalBox with eq := 0 }", "g0000"),
    "empty_layout": (
        "release",
        "goalBox",
        "{ g0000 with spec := {g0000.spec with bits := 0} }",
    ),
    "zero_duration": ("release", "goalBox", "{ g0000 with ticks := 0 }"),
    "change_scale": ("release", "goalBox", "{ g0000 with scale := 2 * g0000.scale }"),
    "wrong_polynomials": ("release", "goalBox", "{ g0000 with q := g0000.uvw }"),
    "wrong_distances": ("release", "goalBox", "{ g0000 with uvw := g0000.q }"),
    "zero_position_reserve": ("release", "goalBox", "{ g0000 with qSlack := 0 }"),
    "zero_speed_reserve": ("release", "goalBox", "{ g0000 with vSlack := 0 }"),
    "second_step": ("release", "goalBox", "g0001"),
}


def render(source, right=False):
    label, relation, start_name, predicate, scope = (
        ("link", "Route", "firstBox", "edge", "Pythagoras")
        if right
        else ("proof", "Ledger", "release", "linked", "Radix")
    )
    pre, first = source.split(
        f"private theorem {label}0000 : {relation} {start_name} ", 1
    )
    goal = first.split(" :=\n", 1)[0]
    step1 = first.split("private noncomputable def g0001", 1)[1].split(
        f"private theorem {label}0001", 1
    )[0]
    lean = pre + "private noncomputable def g0001" + step1
    lean += f"private noncomputable def goalBox : Box := {goal}\n\n"
    lean += f"private theorem accepted : {predicate} {start_name} goalBox g0000 = true := by decide +kernel\n\n"
    for name, (start, end, g) in CASES.items():
        start = start.replace("release", start_name)
        lean += f"private theorem reject_{name} : {predicate} {start} {end} {g} = false := by decide +kernel\n\n"
    return lean + f"end ThreeBody.Space.Newton.{scope}\n"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("run", type=Path, help="directory containing the generated proof")
    p.add_argument("--right", action="store_true", help="use the 36,77,85 criterion")
    args = p.parse_args()
    folder_name = "RightProof" if args.right else "BurrauProof"
    src = args.run.resolve(strict=True) / folder_name
    if not os.environ.get("LEAN_PATH"):
        p.error("run under lake env")
    saved = Path.cwd()
    paths = [
        str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p
    ]
    with tempfile.TemporaryDirectory() as folder:
        os.chdir(folder)
        try:
            os.environ["LEAN_PATH"] = os.pathsep.join([str(Path.cwd()), *paths])
            Path("logs").mkdir()
            Path(folder_name).mkdir()
            for f in ("tile0000.bin", "tile0001.bin"):
                shutil.copyfile(src / f, Path(folder_name) / f)
            block = (src / "Block0000.lean").read_text(encoding="utf-8")
            Path("KernelControls.lean").write_text(
                render(block, args.right), encoding="utf-8"
            )
            check_module("KernelControls")
        finally:
            os.chdir(saved)
    print(
        f"PASS one valid link and {len(CASES)} rejections by kernel reduction and replay"
    )


if __name__ == "__main__":
    main()
