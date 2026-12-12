"""Run a three-body prediction on a JSON file or a reproducible example."""

from __future__ import annotations

import argparse
import json
import sys
from fractions import Fraction as F
from pathlib import Path

from .forecast import Search, Window, predict
from .validated_three_body import UnverifiedStep

EXAMPLES = Path(__file__).resolve().parents[1] / "examples"


def rational(x):
    if type(x) not in (int, str):
        raise TypeError(
            "Use integers or quoted rational numbers, including quoted decimals"
        )
    return F(x)


def _check(obj, allowed, required=()):
    if type(obj) is not dict or set(obj) - set(allowed) or set(required) - set(obj):
        raise ValueError(
            f"Expected keys drawn from {allowed}, with {required} required"
        )


def _unique(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("Duplicate JSON key")
    return obj


def parse_request(text):
    r = json.loads(text, object_pairs_hook=_unique)
    _check(
        r,
        (
            "positions",
            "velocities",
            "masses",
            "gravity",
            "times",
            "velocity_times",
            "windows",
            "search",
            "tolerance",
        ),
        ("positions", "velocities"),
    )

    def numbers(seq):
        if type(seq) is not list:
            raise TypeError("Expected JSON array")
        return tuple(map(rational, seq))

    def rows(name):
        if type(r[name]) is not list:
            raise TypeError("Expected an array of 3-vectors")
        return tuple(map(numbers, r[name]))

    def window(item):
        keys = ("key", "start", "stop")
        _check(item, keys, keys)
        return Window(item["key"], rational(item["start"]), rational(item["stop"]))

    search = None
    if "search" in r:
        s = r["search"]
        keys = ("through", "cutoff")
        _check(s, keys + ("required",), keys)
        search = Search(
            rational(s["through"]), rational(s["cutoff"]), s.get("required", False)
        )
    if type(r.get("windows", [])) is not list:
        raise TypeError("Expected a list of windows")
    return dict(
        positions=rows("positions"),
        velocities=rows("velocities"),
        masses=numbers(r.get("masses", [1, 1, 1])),
        gravity=rational(r.get("gravity", 1)),
        times=numbers(r.get("times", [])),
        velocity_times=numbers(r.get("velocity_times", [])),
        windows=tuple(map(window, r.get("windows", []))),
        search=search,
        tolerance=rational(r.get("tolerance", "1e-10")),
    )


def example(key):
    if key == "binary":
        from research import benchmark_spatial_collision as sc

        t = sc.COLLISION_TIME
        return dict(
            positions=None,
            velocities=None,
            initial=sc.initial_oracle,
            masses=sc.MASSES,
            gravity=sc.GRAVITY,
            times=(t / 2, t, 3 * t / 2),
            velocity_times=(t / 2, 3 * t / 2),
            windows=(
                Window((0, 1), 0, t),
                Window((0, 1), t, 2 * t),
                Window((0, 1), t, t),
                Window("I", 0, 2 * t),
            ),
            tolerance=F(1, 10**10),
        )
    if key not in ("triangle", "seven", "triple"):
        raise ValueError("Unknown example")
    return parse_request((EXAMPLES / (key + ".json")).read_text())


def _decimal(k, places):
    digits = str(abs(k)).zfill(places + 1)
    return ("-" if k < 0 else "") + (digits[:-places] + "." + digits[-places:]).rstrip(
        "0"
    ).rstrip(".")


def render(result, tolerance, *, exact=False):
    """Result has half a tolerance of slack for outward decimal rounding."""
    places = 1
    while 10**places * tolerance < 8:
        places += 1
    places += 3

    def box(x):
        if x.width > tolerance / 2:
            raise ValueError("Insufficient slack for requested decimal precision")
        if exact:
            return [hex(x.lo), hex(x.hi)]
        lo = (x.lo * 10**places) >> x.bits
        hi = -((-x.hi * 10**places) >> x.bits)
        return [_decimal(lo, places), _decimal(hi, places)]

    data = dict(
        status="enclosed",
        method=result.method,
        interval_format=(
            "hexadecimal numerators over 2^fractional_bits"
            if exact
            else "outward decimal endpoints"
        ),
        tolerance=str(tolerance),
        fractional_bits=result.bits,
        traces=[
            dict(
                direction="past" if tr.steps and tr.steps[0].width < 0 else "future",
                cells=len(tr.steps),
                degree=tr.plan.degree,
            )
            for tr in result.traces
        ],
        positions=[
            dict(time=str(t), xyz=[[box(z) for z in row] for row in q])
            for t, q in zip(result.times, result.positions, strict=True)
        ],
        velocities=[
            dict(time=str(t), xyz=[[box(z) for z in row] for row in q])
            for t, q in zip(result.velocity_times, result.velocities, strict=True)
        ],
        windows=[
            dict(
                key=w.window.key,
                start=str(w.window.start),
                stop=str(w.window.stop),
                minimum=box(w.minimum),
                maximum=box(w.maximum),
            )
            for w in result.extrema
        ],
    )
    if result.terminal is not None:
        data["proved_total_collision_time"] = str(result.terminal)
    if result.search:
        s = dict(through=str(result.search.through), cutoff=str(result.search.cutoff))
        if result.events is None:
            s.update(status="unresolved", reason=result.unresolved)
        else:
            s.update(
                status="certified",
                count=len(result.events),
                strict_chronology=all(
                    a.time.hi < b.time.lo
                    for a, b in zip(result.events, result.events[1:])
                ),
                events=[
                    dict(pair=e.pair, time=box(e.time), distance=box(e.distance))
                    for e in result.events
                ],
            )
        data["search"] = s
    return data


def main(args=None):
    parser = argparse.ArgumentParser(
        description=__doc__,
        epilog="Indices are 0,1,2. Enclose positions strictly before any total collision, including at isolated binary collisions.",
    )
    files = parser.add_mutually_exclusive_group(required=True)
    files.add_argument(
        "file", nargs="?", type=Path, help="JSON file, or - for standard input"
    )
    files.add_argument("--example", choices=("triangle", "binary", "seven", "triple"))
    parser.add_argument(
        "--series",
        action="store_true",
        help="Python integer cells only. Allow three attempts by default.",
    )
    parser.add_argument(
        "--complete",
        action="store_true",
        help="Allow unlimited series refinement. Requires a promise that the full request lies strictly inside the lifetime, unless the parabolic identity is detected. Request velocities only away from collisions. Required searches also need strict margins.",
    )
    parser.add_argument(
        "--exact",
        action="store_true",
        help="Print exact dyadic boxes with hexadecimal numerators",
    )
    ns = parser.parse_args(args)
    try:
        r = (
            example(ns.example)
            if ns.example
            else parse_request(
                sys.stdin.read() if str(ns.file) == "-" else ns.file.read_text()
            )
        )
        tol = r.pop("tolerance")
        result = predict(
            **r,
            tolerance=tol / 2,
            native_rounds=0 if ns.series else 4,
            series_rounds=None if ns.complete else (3 if ns.series else 0),
        )
        data = render(result, tol, exact=ns.exact)
    except (TypeError, ValueError, OSError, ZeroDivisionError, UnverifiedStep) as exc:
        print(
            json.dumps(
                dict(
                    status="unresolved"
                    if isinstance(exc, UnverifiedStep)
                    else "invalid",
                    reason=str(exc),
                )
            ),
            file=sys.stderr,
        )
        return 2
    print(json.dumps(data, indent=2))
    return 1 if result.unresolved else 0


if __name__ == "__main__":
    raise SystemExit(main())
