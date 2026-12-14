"""Make sure the Lean reader rejects damaged and incomplete certificates.

Use the same reader command as for a good certificate, omitting the file name.
The first two panels suffice. No full additional orbit computation is needed.
"""

from __future__ import annotations

import argparse
import pathlib
import subprocess
import tempfile


def change(lines: list[str], row: int, col: int, value: str) -> list[str]:
    altered = lines.copy()
    fields = altered[row].split()
    if fields[col] == value:
        raise ValueError("test made no change")
    fields[col] = value
    altered[row] = " ".join(fields) + "\n"
    return altered


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("witness", type=pathlib.Path)
    p.add_argument("reader", nargs=argparse.REMAINDER)
    args = p.parse_args()
    cmd = args.reader or ["lake", "env", "lean", "--run", "RunBurrau.lean"]
    with args.witness.open("r", encoding="ascii") as f:
        panel = [next(f) for _ in range(13)]
        second = [next(f) for _ in range(13)]
    scale = 2 ** int(panel[0].split()[0])
    rejected = "rejected panel 1 at 0"
    short = "terminal box mismatch"
    trials = [
        ("empty", [], short),
        ("truncated after a valid step", panel, short),
        ("missing last polynomial", panel[:-1], "missing polynomial"),
        ("zero denominator", change(panel, 0, 1, "3/0"), "zero denominator"),
        ("zero duration", change(panel, 0, 1, "0"), rejected),
        ("exaggerated clearance", change(panel, 0, 2, str(5 * scale)), rejected),
        ("below required clearance", change(panel, 0, 2, "1"), rejected),
        ("initial position", change(panel, 1, 0, "0"), rejected),
        ("initial velocity", change(panel, 2, 1, str(scale)), rejected),
        ("interior coefficient", change(panel, 5, 3, str(scale)), rejected),
        ("inverse cube", change(panel, 10, 0, "0"), rejected),
        ("reordered steps", second + panel, rejected),
        ("repeated step", panel + panel, "rejected panel 2 at "),
    ]
    with tempfile.TemporaryDirectory() as folder:
        path = pathlib.Path(folder) / "bad.wtn"
        for label, lines, expected in trials:
            path.write_text("".join(lines), encoding="ascii")
            result = subprocess.run(
                [*cmd, str(path)], text=True, capture_output=True, check=False
            )
            if (
                result.returncode <= 0
                or expected not in result.stderr
                or "accepted " in result.stdout
            ):
                raise RuntimeError(f"{label} expected {expected!r}, got {result!r}")
            print("rejected", label)
    print("All", len(trials), "controls passed")


if __name__ == "__main__":
    main()
