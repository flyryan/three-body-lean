"""Recheck the first block after changing individual assumptions.

Supply an output directory from burrau_kernel.py --smoke. Work with a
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


def render(source):
    pre, first = source.split("private theorem proof0000 : Ledger release ", 1)
    goal = first.split(" :=\n", 1)[0]
    step1 = first.split("private noncomputable def g0001", 1)[1].split(
        "private theorem proof0001", 1
    )[0]
    lean = pre + "private noncomputable def g0001" + step1
    lean += f"private noncomputable def goalBox : Box := {goal}\n\n"
    lean += "private theorem accepted : linked release goalBox g0000 = true := by decide +kernel\n\n"
    for name, (start, end, g) in CASES.items():
        lean += f"private theorem reject_{name} : linked {start} {end} {g} = false := by decide +kernel\n\n"
    return lean + "end ThreeBody.Space.Newton.Radix\n"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("smoke", type=Path, help="output directory from the two-step check")
    src = p.parse_args().smoke.resolve(strict=True) / "BurrauProof"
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
            Path("BurrauProof").mkdir()
            for f in ("tile0000.bin", "tile0001.bin"):
                shutil.copyfile(src / f, Path("BurrauProof") / f)
            block = (src / "Block0000.lean").read_text(encoding="utf-8")
            Path("KernelControls.lean").write_text(render(block), encoding="utf-8")
            check_module("KernelControls")
        finally:
            os.chdir(saved)
    print(
        f"PASS one valid link and {len(CASES)} rejections by kernel reduction and replay"
    )


if __name__ == "__main__":
    main()
