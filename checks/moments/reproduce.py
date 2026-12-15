"""Rebuild the order-seven proof data and check the small rational calculations.

Run from the repository root after the Lean build. Lean checks the resulting
proofs in a separate step. This comparison uses only Python's standard library,
the pinned Lean project and the order-five and order-seven exporters.
"""

from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
SOURCE = ROOT / "ThreeBody"
RAW = "08afc8cc2180ffa15ae6d338609fc1cf78aab3c52910093bcf42eaac2ef332d3"
ORDERED = "41649ce5d23a9b2fd16a81e077868d023a7d925f2f73f3faba05a78b09ada6c2"
WRAPPERS = {"WaveSevenReadout", "WaveSevenControls", "WaveSevenResults",
            "WaveSevenExample", "WaveSevenUse"}


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def compare(folder):
    names = (folder / "modules.txt").read_text().splitlines()
    require(len(names) == len(set(names)) == 150, "wrong number of proof modules")
    require(names[-1] == "WaveSevenSeal", "missing final certificate")
    require(all(re.fullmatch("WaveSeven[A-Za-z0-9]+", n) for n in names),
            "invalid module name")
    expected = {p.stem for p in SOURCE.glob("WaveSeven*.lean")} - WRAPPERS
    require(set(names) == expected, "the regenerated set differs from the checked set")
    digest = sha256()
    for name in names:
        file = name + ".lean"
        data = (folder / file).read_bytes()
        require(data == (SOURCE / file).read_bytes(), f"{file} differs from checked source")
        digest.update(f"{sha256(data).hexdigest()}  {file}\n".encode())
    require(digest.hexdigest() == ORDERED, "unexpected ordered source checksum list")
    print(f"All {len(names)} generated modules match byte for byte.")
    print(f"SHA-256 of the ordered source checksum list is {digest.hexdigest()}.")


def regenerate():
    with TemporaryDirectory(prefix="wave-seven-") as tmp:
        folder = Path(tmp)
        raw = folder / "order7.raw"
        with raw.open("wb") as out:
            subprocess.run(["lake", "env", "lean", "-j1", "-M7600", "--run",
                            "checks/moments/WaveSevenExport.lean"],
                           cwd=ROOT, check=True, stdout=out)
        digest = sha256(raw.read_bytes()).hexdigest()
        require(digest == RAW, f"unexpected order-seven data digest {digest}")
        print(f"SHA-256 of the order-seven data is {digest}.", flush=True)
        target = folder / "proofs"
        subprocess.run([sys.executable, "-B", str(HERE / "kernel7.py"),
                        str(raw), str(target)], check=True, cwd=folder)
        compare(target)
        # Deliberately damage only the regenerated temporary copy.
        with (target / "WaveSevenSeal.lean").open("ab") as out:
            out.write(b"-- altered\n")
        try:
            compare(target)
        except ValueError as exc:
            require(str(exc) == "WaveSevenSeal.lean differs from checked source", str(exc))
            print("A change to the temporary seal was detected.")
        else:
            raise ValueError("the source comparison missed a damaged seal")


def estimate(n):
    speed = F(993981891, 10**9)
    radius = F(3117652, 100) + F(15615, 10000) * (n - 19639)
    return F(9, 20) / speed * (1 - 2 / (speed**2 * radius)) / radius**2 - F(180361783139, 10**17)


def arithmetic():
    left, right = -F(18031526, 10**13), -F(18031516, 10**13)
    width = right - left
    margin = F(9, 10**16)
    room = F(24, 10**16)
    require(width == F(1, 10**12), "velocity interval")
    require(estimate(19651) + 2 * room < left, "neighbor below interval")
    require(right < estimate(19628) - 2 * room, "neighbor above interval")
    settings = [estimate(n) for n in range(19629, 19651)]
    require(all(left + room < k - margin and k + margin < right - room
                for k in settings), "a window crosses an endpoint")
    require(all(k - l > 2 * (margin + room) for k, l in zip(settings, settings[1:])),
            "two windows could overlap")
    print("All 22 estimated settings have separate windows within the velocity interval.")
    early, late = F(1570796296, 10**9), F(1570796358, 10**9)
    epoch = F(19639) + F(1, 2)
    require(F(308496538, 10000) < early * epoch < late * epoch < F(308496551, 10000),
            "closest-pass clock")
    inner, outer = F(198418, 10**22), F(20162, 10**21)
    shift = F(1, 10**18) + F(3, 10**17) / 384
    goal = F(1, 10**34)
    require(F(254, 1000) * inner**2 < goal < F(246, 1000) * outer**2,
            "distance bounds")
    require(shift < inner and outer + shift < room, "rounding allowance")
    for label, delta, bottom, top in (
        ("exact", 0, F(8730392, 10**10), F(887128, 10**9)),
        ("rounded", shift, F(8256017, 10**10), F(9345655, 10**10)),
    ):
        require(44 * (inner - delta) / width == bottom, label + " lower fraction")
        require(44 * (outer + delta) / width == top, label + " upper fraction")
        print(f"Probability bounds for {label} inputs are {bottom} through {top}.")


if __name__ == "__main__":
    arithmetic()
    regenerate()
