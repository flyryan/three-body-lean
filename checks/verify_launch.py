"""Test the command-line interface against the kernel-checked launch examples.

Use after lake build ThreeBody. The kernel checks the example results
independently of these interface tests.
"""
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
CMD = ["lake", "env", "lean", "--run", "RunLaunch.lean"]


def check(text: str, output: str, code: int = 0) -> None:
    result = subprocess.run(
        [*CMD, *text.split()], cwd=ROOT, capture_output=True, text=True
    )
    actual = result.stdout + result.stderr
    if result.returncode != code or output not in actual or "warning:" in actual:
        raise RuntimeError(
            f"Failed for {text!r}, expected exit {code} and {output!r}.\n"
            f"Exit {result.returncode}\n{actual}"
        )
    print("PASS", output)


def main() -> None:
    triangle = "2 17 26 41 1/378 0 0 1 0 3/5 7/10"
    check("", "Sign of the threshold expression")
    check("--help", "Use integers")
    check(f"count {triangle} -35/8", "exactly two at energy -35/8")
    check(f"count {triangle} -20/3", "undecided at energy -20/3")
    check(
        "test 2 1 9 7 60795/316 0 0 3 0 3 4 0 0 -30 7 -30 -49",
        "triple collision excluded (inward speed)",
    )
    check(
        f"test {triangle} 0 0 -7459/15000 -287/60000 -2263/7500 -10409/30000",
        "direct collapse excluded (shape improves too slowly)",
    )
    check(
        f"test {triangle} 0 0 -7459/7500 -287/30000 -2263/3750 -10409/15000",
        "direct collapse excluded (shape improves too slowly)",
    )
    check(
        f"test {triangle} 0 0 -7459/3750 -287/15000 -2263/1875 -10409/7500",
        "direct collapse excluded (turning direction)",
    )
    legs = "test 2 1 1 1 1 0 0 3 0 0 4 0 0"
    check(f"{legs} 0 -1/10 3/40 -2/5", "direct collapse excluded (turning direction)")
    check(f"{legs} 0 1/10 9/40 -2/5", "undecided\nCentered energy     negative\nDirect launches     at least two")
    check("test 3 1 2 5 1 0 0 0 1 1 0 1 0 1 0 0 0 2 2 0 2 0 2", "direct collapse")
    check(
        "test 4 1 2 5 1 0 0 0 0 1 0 0 0 1/2 1/2 1/2 1/2 0 0 0 0 4 0 0 0 2 2 2 2",
        "Centered energy     zero",
    )
    check("count 2 1 1 1 1 0 0 1 0 2 0 1", "outside domain")
    check("count 2 17 26 41 0 0 0 1 0 3/5 7/10 -35/8", "Masses and gravity must be positive", 2)
    check("count 2 17 26 41 1/0 0 0 1 0 3/5 7/10 -35/8", "Expected rational", 2)
    check("test 2 1 1 1 1 0 0 1 0 2 0", "number of coordinates", 2)
    check("test 2 1 1 1 1 0 0 1 0 0 1 0 0 1 1 2 2 2", "number of coordinates", 2)
    check("count 1 1 1 1 1 0 0 1 0", "at least 2", 2)
    print("All 18 launch interface checks passed.")


if __name__ == "__main__":
    main()
