"""Replay the timing results against a completed Burrau kernel build."""

import argparse
import os
import shutil
from pathlib import Path

from burrau_kernel import ROOT, audit, check_module


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proof", type=Path, help="completed burrau_kernel.py directory")
    parser.add_argument("out", type=Path, help="new timing verification directory")
    args = parser.parse_args()
    proof = args.proof.resolve(strict=True)
    if not (proof / "BurrauKernel.olean").is_file():
        parser.error("a completed proof is required")
    work = args.out.resolve()
    paths = [str(work), str(proof)] + [
        str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p
    ]
    os.environ["LEAN_PATH"] = os.pathsep.join(paths)
    work.mkdir(parents=True, exist_ok=False)
    os.chdir(work)
    Path("logs").mkdir()
    shutil.copyfile(ROOT / "BurrauTiming.lean", "BurrauTiming.lean")
    check_module("BurrauTiming")
    names = ("two_units", "two_units_spatial")
    audit(["ThreeBody.Space.Burrau." + name for name in names], "BurrauTiming")


if __name__ == "__main__":
    main()
