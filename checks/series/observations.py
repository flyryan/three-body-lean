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
    parser.add_argument(
        "--orbits", action="store_true", help="also check the limiting periodic motions and relative speeds"
    )
    parser.add_argument(
        "--readings", action="store_true", help="also check recovery of the masses, energy and periodic separation"
    )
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
    if args.orbits or args.readings:
        Path("AuditKernel.lean").rename("AuditObservations.lean")
        Path("logs/audit.log").rename("logs/observations.audit.log")
    if args.orbits:
        shutil.copyfile(ROOT / "Orbits.lean", "Orbits.lean")
        check_module("Orbits")
        names = (
            "burrau_family", "burrau_at_rest", "second_family", "second_at_rest",
            "burrau_speeds", "burrau_speeds_at_rest", "second_speeds", "second_speeds_at_rest",
            "burrau_reversal", "burrau_reversal_at_rest", "second_reversal", "second_reversal_at_rest",
        )
        audit(["ThreeBody.Space.Tidal.Scattering." + n for n in names], "Orbits")
    if args.readings:
        if args.orbits:
            Path("AuditKernel.lean").rename("AuditOrbits.lean")
            Path("logs/audit.log").rename("logs/orbits.audit.log")
        shutil.copyfile(ROOT / "Readings.lean", "Readings.lean")
        check_module("Readings")
        names = (
            "burrau_box", "burrau_rest", "second_box", "second_rest",
            "burrau_masses_box", "burrau_masses", "second_masses_box", "second_masses_rest",
        )
        audit(["ThreeBody.Space.Tidal.LongRange.Echo." + n for n in names], "Readings")


if __name__ == "__main__":
    main()
