"""Check the observation times using both completed right-triangle builds."""

import argparse
import os
import shutil
from pathlib import Path

from burrau_kernel import ROOT, audit, check_module


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("burrau", type=Path, help="completed burrau_kernel.py directory")
    parser.add_argument("second", type=Path, help="completed right_triangle.py directory")
    parser.add_argument("out", type=Path, help="new verification directory")
    args = parser.parse_args()
    first = args.burrau.resolve(strict=True)
    second = args.second.resolve(strict=True)
    for path in [first / "BurrauKernel.olean", second / "RightProof/Complete.olean"]:
        if not path.is_file():
            parser.error(f"missing proof module {path}")
    work = args.out.resolve()
    paths = [str(work), str(first), str(second)] + [
        str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p
    ]
    os.environ["LEAN_PATH"] = os.pathsep.join(paths)
    work.mkdir(parents=True, exist_ok=False)
    os.chdir(work)
    Path("logs").mkdir()
    shutil.copyfile(ROOT / "Observations.lean", "Observations.lean")
    check_module("Observations")
    names = ("first_triangle", "first_at_rest", "second_triangle", "second_at_rest")
    audit(["ThreeBody.Space.Tidal.Detection." + n for n in names], "Observations")


if __name__ == "__main__":
    main()
