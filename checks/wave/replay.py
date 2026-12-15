"""Recompute the saved outputs with Lean. Start this script with lake env."""
from argparse import ArgumentParser
from pathlib import Path
import subprocess

from probe import ARGS, CASES
from distance import GAPS

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=["probe", "distance"])
    parser.add_argument("order", choices=[6, 8, 12], type=int)
    args = parser.parse_args()
    name = args.command
    n = args.order
    runner = "WaveProbe.lean" if name == "probe" else "WaveDistance.lean"
    trials = ARGS if name == "probe" else GAPS[n].split()
    bits, rounds = (240, 7) if n == 12 else (192, 6)
    cases = CASES[:1] if n == 12 else CASES
    saved = (HERE / f"{name}{n}.txt").read_bytes()
    result = bytearray()
    for mode, value in cases:
        command = ["lean", "--run", runner, str(bits), str(n), str(rounds), mode,
                   str(value.numerator), str(value.denominator), *trials]
        block = subprocess.check_output(command, cwd=ROOT)
        result.extend(block)
        if not saved.startswith(result):
            raise ValueError(f"Mismatch through {mode} {value}")
        print(mode, value, len(block.splitlines()), "rows matched", flush=True)
    if result != saved:
        raise ValueError("Unexpected trailing rows")
    print(name, n, len(result.splitlines()), "rows reproduced byte for byte")


if __name__ == "__main__":
    main()
