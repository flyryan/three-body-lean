"""Verify the checked-in order-five input and the finite probability arithmetic.

Run from the project root after building ThreeBody.WaveFiveResults. This
companion check needs the pinned Lean installation and Python's standard
library. The actual proof has no dependency on this program.
"""

from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
SOURCE = ROOT / "ThreeBody"
DIGEST = "69f1605e9d1caba7aa165264b261f6d50331a16d716d5344d798f28ce482681b"
MODULES = tuple("WaveFive" + name for name in (
    "Input", "Lo", "Hi", "Field", "Rates", "Seal", "Launch", "Boxes"
))


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def compare(folder):
    names = tuple((folder / "modules.txt").read_text().splitlines())
    require(names == MODULES, "wrong list of generated modules")
    for name in names:
        filename = name + ".lean"
        require((folder / filename).read_bytes() == (SOURCE / filename).read_bytes(),
                f"{filename} differs from the checked source")


def regenerate():
    with TemporaryDirectory(prefix="wave-five-") as work:
        folder = Path(work)
        raw = folder / "order5.raw"
        with raw.open("wb") as out:
            subprocess.run(["lake", "env", "lean", "--run",
                            "checks/wavekernel/WaveExport.lean", "5"],
                           cwd=ROOT, check=True, stdout=out)
        digest = sha256(raw.read_bytes()).hexdigest()
        require(digest == DIGEST, f"unexpected order-five SHA-256 {digest}")
        subprocess.run([sys.executable, "-B", str(HERE / "assemble.py"),
                        str(raw), str(folder)], check=True)
        compare(folder)
        print(f"SHA-256 {digest}")
        print("All eight generated modules match byte for byte.")
        damaged = folder / "WaveFiveLaunch.lean"
        clean = damaged.read_bytes()
        altered = clean.replace(b"18036201", b"18036200", 1)
        require(altered != clean, "test did not change the lower endpoint")
        damaged.write_bytes(altered)
        try:
            compare(folder)
        except ValueError as err:
            require(str(err).startswith("WaveFiveLaunch.lean differs"), str(err))
        else:
            raise ValueError("failed to detect altered endpoint")
        print("The file comparison rejected an altered endpoint.")


def arithmetic():
    # These inequalities assume the Lean results for the pass count,
    # spacing, speed response and distance on each pass.
    width = F(18031526-18031516, 10**13)
    near, far = F(187, 10**19), F(213, 10**19)
    change = F(1, 10**18) + F(3, 10**17) / 384
    target = F(1, 10**34)
    require(width == F(1, 10**12), "velocity width")
    require(2 * far < F(4571, 10**17), "interior windows overlap")
    require(F(254, 1000) * (near + change)**2 < target, "inner radius")
    require(far > change and F(246, 1000) * (far - change)**2 > target,
            "outer radius")
    lower = (21 - 2) * 2 * near / width
    upper = (22 + 1) * 2 * far / width
    require(lower == F(7106, 10**7) and upper == F(9798, 10**7)
            and upper < F(1, 1000), "fraction bounds")
    print(f"Exact interval arithmetic gives fractions {lower} through {upper}.")


if __name__ == "__main__":
    arithmetic()
    regenerate()
