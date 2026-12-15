"""Optional low-concurrency route to the same Lean theorem.

Batches are chosen from the imports. Lake still decides what must be built.
Running the script again after interruption lets Lake reuse completed work.
"""
from argparse import ArgumentParser
from os import environ
from pathlib import Path
import re
from subprocess import run

ROOT = Path(__file__).resolve().parents[2]
TARGET = "SpatialNoiseResults"


def batches(width):
    """Place the parallel arithmetic checks before their importers."""
    source = ROOT / "ThreeBody"
    deps = {}
    for path in source.glob("WaveSeven*.lean"):
        deps[path.stem] = set(re.findall(
            r"^public import ThreeBody\.(WaveSeven\w+)$", path.read_text(), re.M))
    if "WaveSevenReadout" not in deps:
        raise ValueError("missing order-seven certificate")
    done = set()
    while deps:
        ready = sorted(k for k, v in deps.items() if v <= done)
        if not ready:
            raise ValueError("cycle or missing import in the order-seven sources")
        for i in range(0, len(ready), width):
            group = ready[i:i + width]
            yield group
            for name in group:
                del deps[name]
                done.add(name)
    yield [TARGET]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--batch", type=int, default=3, choices=range(1, 9),
                        help="maximum number of order-seven targets per Lake command")
    parser.add_argument("--list", action="store_true", help="show the build plan and exit")
    args = parser.parse_args()
    env = dict(environ)
    env.setdefault("LEAN_NUM_THREADS", "2")
    plan = list(batches(args.batch))
    for i, names in enumerate(plan, 1):
        print(f"{i}/{len(plan)}", *names, flush=True)
        if not args.list:
            run(["lake", "build", *("ThreeBody." + name for name in names)],
                cwd=ROOT, env=env, check=True)


if __name__ == "__main__":
    main()
