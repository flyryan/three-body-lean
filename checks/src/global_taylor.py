"""Compile the lineup and flyby checker in a temporary directory and encode its input."""

import os
import shlex
import shutil
import subprocess
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory


@lru_cache(maxsize=1)
def _backend():
    compiler = shlex.split(os.environ.get("CXX", "c++"))
    flags = ["-lgmpxx", "-lgmp"]
    if shutil.which("pkg-config"):
        lookup = subprocess.run(
            ["pkg-config", "--cflags", "--libs", "gmpxx"],
            capture_output=True,
            text=True,
        )
        if not lookup.returncode:
            flags = shlex.split(lookup.stdout)
    directory = TemporaryDirectory(prefix="three-body-global-")
    exe = Path(directory.name) / "taylor"
    source = Path(__file__).with_suffix(".cpp")
    build = subprocess.run(
        [*compiler, "-std=c++17", "-O3", str(source), *flags, "-o", str(exe)],
        capture_output=True,
        text=True,
    )
    if build.returncode:
        directory.cleanup()
        raise RuntimeError(
            "The lineup and flyby checks require C++17 and GMP with gmpxx.\n" + build.stderr
        )
    return directory, exe


def _serialize_graph(nodes, outputs):
    for idx, (op, *args) in enumerate(nodes):
        if op == "input":
            if args != [idx]:
                raise ValueError("Inputs must be first and in order")
            yield "i"
        elif op == "constant":
            (c,) = args
            yield f"c {c.lo} {c.hi}"
        elif op == "scale":
            i, c = args
            yield f"s {i} {c.lo} {c.hi}"
        elif op in ("add", "mul"):
            i, j = args
            yield ("+" if op == "add" else "*") + f" {i} {j}"
        else:
            raise ValueError(f"Unknown graph operation {op}")
    yield " ".join(map(str, outputs))
