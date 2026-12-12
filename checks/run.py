"""Run selected numerical and symbolic checks independently of Lean."""

import argparse
from importlib.metadata import PackageNotFoundError, version
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
GROUPS = {
    "encounters": ("cycle_jump",),
    "probability": ("flux_budget",),
    "size": (
        "collision_trace_coefficients",
        "binary_identification",
        "binary_uniqueness",
        "binary_cutoff",
        "collapse_inertia",
    ),
    "collapse": ("direct_fold", "prompt_collapse"),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("topic", nargs="?", choices=[*GROUPS, "all"], default="all")
    topic = parser.parse_args().topic
    if not __debug__:
        parser.error("Run without -O or -OO. These checks use Python assertions.")
    versions = []
    for requirement in (ROOT / "requirements.txt").read_text().splitlines():
        name, expected = requirement.split("==")
        try:
            actual = version(name)
        except PackageNotFoundError:
            parser.error(f"Missing {name}. Install checks/requirements.txt in the active environment.")
        versions.append(f"{name} {actual}")
        if actual != expected:
            print(f"The tested version of {name} is {expected}. Found {actual}.", flush=True)
    print("Python", sys.version.split()[0], ", ".join(versions), flush=True)
    env = dict(os.environ, OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1",
               VECLIB_MAXIMUM_THREADS="1", MKL_NUM_THREADS="1")
    expected_count = sum(len(names) for group, names in GROUPS.items() if topic in ('all', group))
    completed = 0
    for group, names in GROUPS.items():
        if topic not in ("all", group):
            continue
        for name in names:
            path = ROOT / "research" / f"verify_{name}.py"
            print(f"\nRunning {path.name}", flush=True)
            check = subprocess.run(
                [sys.executable, "-I", "-B", "-u", str(path)], cwd=ROOT, env=env
            )
            if check.returncode:
                print(f"{path.name} failed. The remaining checks did not run.", file=sys.stderr)
                return 1
            completed += 1
    if completed != expected_count:
        print(f"Ran {completed} of {expected_count} selected checks.", file=sys.stderr)
        return 1
    print(f"\nPassed {completed} of {expected_count} selected calculation checks.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
