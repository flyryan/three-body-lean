"""Cross-check the whole-window and ordinary-time prediction interface."""

from __future__ import annotations

import json
import sys
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from research import benchmark_spatial_collision as sc
from src import global_flow as gf
from src import global_taylor as gt
from src import priced_seven as ps
from src.forecast import Window, predict
from src.predict import example, render
from src.validated_three_body import UnverifiedStep


def overlap(a, b):
    return max(a.lower, b.lower) <= min(a.upper, b.upper)


def compare(rows, truth, *, include=False):
    for x, y in zip(gf.flatten(rows), gf.flatten(truth), strict=True):
        if include:
            assert x.lower <= y.lower <= y.upper <= x.upper
        else:
            assert overlap(x, y)


def run(key, series=False):
    args = example(key)
    tol = args.pop("tolerance")
    ans = predict(
        **args,
        tolerance=tol / 2,
        native_rounds=0 if series else 4,
        series_rounds=None if series else 0,
    )
    assert ans.max_width <= tol / 2 and ans.unresolved is None
    # Reparse every coordinate and event after decimal presentation.
    out = json.loads(json.dumps(render(ans, tol)))

    def check(pair, x):
        a, b = map(F, pair)
        assert a <= x.lower <= x.upper <= b and b - a <= tol

    for tag, target in (("positions", ans.positions), ("velocities", ans.velocities)):
        for q, p in zip(out[tag], target, strict=True):
            for pair, z in zip(gf.flatten(q["xyz"]), gf.flatten(p), strict=True):
                check(pair, z)
    for a, w in zip(out["windows"], ans.extrema, strict=True):
        check(a["minimum"], w.minimum)
        check(a["maximum"], w.maximum)
    if ans.search:
        assert out["search"]["status"] == "certified"
        for a, v in zip(out["search"]["events"], ans.events, strict=True):
            check(a["time"], v.time)
            check(a["distance"], v.distance)
    print(
        key,
        ans.method,
        "cells",
        [len(tr.steps) for tr in ans.traces],
        "degrees",
        [tr.plan.degree for tr in ans.traces],
        "max width",
        float(ans.max_width),
        "Bernstein splits",
        sum(w.subdivisions for w in ans.extrema),
        flush=True,
    )
    return ans


def cross(key):
    p = run(key, True)
    b = run(key)
    assert p.method == "series" and b.method == "native"
    for x, y in zip(
        p.positions + p.velocities, b.positions + b.velocities, strict=True
    ):
        compare(x, y)
    for x, y in zip(p.extrema, b.extrema, strict=True):
        assert (
            x.window == y.window
            and overlap(x.minimum, y.minimum)
            and overlap(x.maximum, y.maximum)
        )
    # Compare each pure-integer cell against an independently checked
    # chain with half its lengths, starting again at time zero.
    for tr in p.traces:
        v = tr.data.state
        for c in tr.steps:
            u, w = gt.integrate(tr.data, c.width / 2, 2, 76, state=v)
            v = w.endpoint()
            for t, a in ((F(1, 2), u.endpoint()), (1, v)):
                z = c.box(t, t)
                assert all(overlap(i, j) for i, j in zip(z, a, strict=True))
    return p


def binary():
    p = cross("binary")
    t = sc.COLLISION_TIME
    xyz = tuple(gf.multiply(c, sc.Y) for c in (F(-4, 7), F(-4, 7), F(3, 7)))
    assert all(
        z.contains(v)
        for z, v in zip(gf.flatten(p.positions[1]), gf.flatten(xyz), strict=True)
    )
    for w in p.extrema[:3]:
        assert w.minimum.contains(0)
    assert p.extrema[2].maximum.contains(0)
    for dt, q, v in zip((-t / 2, t / 2), p.positions[::2], p.velocities, strict=True):
        ref = sc.ordinary_seed_state(dt, 128)[-1]
        compare(q, ref.positions)
        compare(v, ref.velocities)
    # Test both sides of the singular time and a single-point inertia.
    args = example("binary")
    args["velocity_times"] = (t,)
    try:
        predict(**args, native_rounds=1)
    except UnverifiedStep:
        pass
    else:
        raise AssertionError("Accepted a velocity at collision")
    from src.closed_window import extrema

    w = extrema(p.traces[0], Window("I", t, t), F(1, 10**9))
    assert w.minimum.contains(F(300, 7)) and w.maximum.contains(F(300, 7))
    print(
        "Both window edges, a point at binary and regular velocities agree with the one-pair chart.",
        flush=True,
    )


def seven():
    p = run("seven")
    args = example("seven")
    assert (
        ps.pack(args["positions"], args["velocities"], args["masses"], args["gravity"])
        == ps.CENTER
    )
    ref = ps.solve(bits=60)
    assert len(p.events) == len(ref) == 7
    for a, b in zip(p.events, ref, strict=True):
        assert (
            a.pair == b.pair
            and overlap(a.time, b.time)
            and overlap(a.distance, b.distance)
        )
    for w in p.extrema:
        inward = [v.distance for v in p.events if v.pair == w.window.key]
        if inward:
            assert any(overlap(v, w.minimum) for v in inward)
            assert all(
                v.lower >= w.minimum.lower or overlap(v, w.minimum) for v in inward
            )
        print(
            "Window",
            w.window.key,
            float(w.minimum.lower),
            float(w.maximum.upper),
            flush=True,
        )
    # The inertia maximum is just *above* I(0), at an interior point.
    assert p.extrema[3].maximum.lower > 60 + F(6, 10**12)
    assert p.extrema[3].maximum.upper < 60 + F(7, 10**12)
    assert p.extrema[2].minimum.upper < F(853, 100000)
    assert min(v.distance.lower for v in ref[:4] + ref[5:]) > F(97, 10000)
    print(
        "All seven event times and distances intersect the separate 864-cell enclosures.",
        flush=True,
    )


def triple():
    t = run("triple")
    assert t.terminal == 1 and all(
        z.lo == z.hi == 0 for z in gf.flatten(t.positions[-1])
    )
    assert t.extrema[0].minimum.upper == 0
    # Bypass the shortcut for an independent regular prefix.
    a = example("triple")
    times = (F(-1, 4), F(1, 2), F(7, 8))
    windows = (Window("I", times[0], times[2]), Window((0, 2), times[1], times[2]))
    req = dict(
        times=times,
        velocity_times=times,
        windows=windows,
        gravity=a["gravity"],
        tolerance=F(1, 10**11),
    )
    q, v = a["positions"], a["velocities"]
    explicit = predict(q, v, **req)
    test = predict(None, None, initial=lambda bits: (q, v), **req)
    assert explicit.terminal == 1 and test.terminal is None and test.method == "native"
    for x, y in zip(
        explicit.positions + explicit.velocities,
        test.positions + test.velocities,
        strict=True,
    ):
        compare(x, y)
    for x, y in zip(explicit.extrema, test.extrema, strict=True):
        assert overlap(x.minimum, y.minimum) and overlap(x.maximum, y.maximum)
    print(
        "Parabolic force test, moving prefix and total endpoint verified.", flush=True
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    cross("triangle")
    binary()
    triple()
    seven()
