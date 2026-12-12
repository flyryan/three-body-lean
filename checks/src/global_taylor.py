"""Validated continuation and physical-time readout of the global flow.

Each Step stores polynomial coefficients and checked uniform error bounds
in integer units of 2**-bits. Convolution and interval AD use GMP. There is
no floating-point component in the proof of existence or accuracy.
"""

from __future__ import annotations

import os
import shlex
import shutil
import subprocess
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory

from .global_flow import Data, N, graph
from .validated_three_body import Interval as I
from .validated_three_body import UnverifiedStep, _rational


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
            "The global solver requires C++17 and GMP with gmpxx.\n" + build.stderr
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


def _horner(p, error, bits, left, right):
    """Enclose P(z) + [-error,error] in ulps for 0 <= left <= z <= right <= 1."""
    if not (0 <= left <= right <= 1):
        raise ValueError("Outside cell")
    if left == right == 1:
        lo = hi = sum(p)
    elif left == right == 0:
        lo = hi = p[0]
    else:
        # Work with outward dyadic endpoints even when the query is rational.
        z = I.bounds(left, right, bits)
        lo = hi = p[-1]
        for x in reversed(p[:-1]):
            lo = x + ((lo * (z.lo if lo >= 0 else z.hi)) >> bits)
            hi = x - ((-hi * (z.hi if hi >= 0 else z.lo)) >> bits)
    return I(lo - error, hi + error, bits)


@dataclass(frozen=True)
class Step:
    bits: int
    width: F
    coefficients: tuple
    radii: tuple
    residuals: tuple

    def box(self, left=0, right=1):
        return tuple(
            _horner(p, r, self.bits, left, right)
            for p, r in zip(self.coefficients, self.radii, strict=True)
        )

    def clock(self, x):
        return _horner(self.coefficients[-1], self.radii[-1], self.bits, x, x)

    def endpoint(self):
        return self.box(1, 1)


def integrate(data: Data, width, count, order, *, pieces=1, guard_bits=24, state=None):
    """Attempt count successive stored steps, failing closed on excess error.

    A negative width integrates toward the past. If state is given, the caller
    supplies a certified enclosure at the new origin for this same system.
    """
    y0 = data.state if state is None else state
    if len(y0) != N or any(not isinstance(x, I) or x.bits != data.bits for x in y0):
        raise ValueError("State precision mismatch")
    nodes, outputs = graph(data.coeff, data.C)
    return integrate_graph(
        nodes, outputs, y0, width, count, order, pieces=pieces, guard_bits=guard_bits
    )


def integrate_graph(
    nodes,
    outputs,
    y0,
    width,
    count,
    order,
    *,
    pieces=1,
    guard_bits=24,
    signed_order=None,
    block=None,
):
    """Enclose a polynomial initial value problem specified by an acyclic graph.

    The input nodes come first. State intervals and graph constants must all
    use the same dyadic precision. Each output is a derivative in that order.
    """
    n = len(y0)
    if not n or len(outputs) != n or any(not isinstance(x, I) for x in y0):
        raise ValueError("One interval per polynomial output required")
    bits = y0[0].bits
    if any(x.bits != bits for x in y0) or any(
        node[-1].bits != bits for node in nodes if node[0] in ("constant", "scale")
    ):
        raise ValueError("State or graph precision mismatch")
    width = _rational(width)
    if not width or any(type(v) is not int for v in (count, order, pieces, guard_bits)):
        raise ValueError("Need a nonzero rational step and integer options")
    if not (
        count > 0
        and 1 <= order <= 2048
        and 1 <= pieces <= 256
        and 0 <= guard_bits <= bits
    ):
        raise ValueError("Invalid method parameters")
    options = (
        n,
        len(nodes),
        bits,
        order,
        pieces,
        count,
        guard_bits,
        width.numerator,
        width.denominator,
    )
    lines = [
        " ".join(map(str, options)),
        *_serialize_graph(nodes, outputs),
    ]
    _, exe = _backend()
    cmd = [str(exe)]
    if signed_order is not None:
        if block is None:
            block = count
        if (
            pieces != 1
            or type(signed_order) is not int
            or not 1 <= signed_order <= order
            or type(block) is not int
            or block < 1
        ):
            raise ValueError("Invalid signed transport options")
        cmd.append("signed")
        lines.append(f"{signed_order} {block}")
    elif block is not None:
        raise ValueError("Block size applies only to signed transport")
    lines.extend(f"{x.lo} {x.hi}" for x in y0)
    run = subprocess.run(
        cmd, input="\n".join(lines) + "\n", text=True, capture_output=True
    )
    if run.returncode:
        raise UnverifiedStep(run.stderr.strip() or f"Solver failed ({run.returncode})")
    lines = run.stdout.splitlines()
    if len(lines) != count * n:
        raise RuntimeError("Incomplete enclosure")
    steps = []
    for i in range(0, len(lines), n):
        rows = [tuple(int(x, 16) for x in s.split()) for s in lines[i : i + n]]
        if any(len(row) != order + 3 or min(row[:2]) < 0 for row in rows):
            raise RuntimeError("Invalid enclosure")
        steps.append(
            Step(
                bits,
                width,
                tuple(r[2:] for r in rows),
                tuple(r[0] for r in rows),
                tuple(r[1] for r in rows),
            )
        )
    return tuple(steps)


def at_time(steps, target, *, rounds=64):
    """Hull at one exact physical time. Uses monotonicity even at a cubic stall.

    Steps must form a single consecutive chain in one direction. The first
    and last clock boxes must prove the target is inside the traced interval.
    """
    target = _rational(target)
    return time_window(steps, target, target, rounds=rounds)


def time_window(steps, lower, upper, *, rounds=64):
    """Enclose all states on a physical clock interval, including both ends."""
    lower, upper = _rational(lower), _rational(upper)
    if lower > upper:
        raise ValueError("Reversed clock interval")
    if not steps or type(rounds) is not int or rounds < 0:
        raise ValueError("Need a chain and a nonnegative depth")
    sign = 1 if steps[0].width > 0 else -1
    if any(s.width * sign <= 0 or s.bits != steps[0].bits for s in steps):
        raise ValueError("Inconsistent chain")
    TL, TR = (lower, upper) if sign > 0 else (-upper, -lower)
    if (steps[0].clock(0) * sign).upper > TL or (steps[-1].clock(1) * sign).lower < TR:
        raise UnverifiedStep("The chain does not bracket this physical time")
    boxes = []
    for s in steps:
        if (s.clock(0) * sign).lower > TR or (s.clock(1) * sign).upper < TL:
            continue
        # Two one-sided searches. An uncertain comparison never removes a
        # possible root, even if its clock box overlaps several cells.
        a, b = F(0), F(1)
        for _ in range(rounds):
            mid = (a + b) / 2
            if (s.clock(mid) * sign).upper < TL:
                a = mid
            else:
                b = mid
        left = a
        a, b = F(0), F(1)
        for _ in range(rounds):
            mid = (a + b) / 2
            if (s.clock(mid) * sign).lower > TR:
                b = mid
            else:
                a = mid
        boxes.append(s.box(left, b))
    if not boxes:
        raise UnverifiedStep("No candidate time cell")
    return tuple(
        I(min(v.lo for v in col), max(v.hi for v in col), steps[0].bits)
        for col in zip(*boxes)
    )
