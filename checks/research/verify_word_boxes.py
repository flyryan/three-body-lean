"""Rebuild and verify all word windows at angular momentum 2/5."""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src import lineup as lu
from src import word_boxes as wb
from src.validated_three_body import UnverifiedStep

MODELS = {"equal": (1, 1, 1), "unequal": (24, 25, 26)}
WIDTHS = (F(22, 10**6), F(46, 10**6), F(65, 10**6))
SPIN = F(2, 5)


def proposals(name):
    raw = json.loads(Path(__file__).with_name("word_seeds.json").read_text())[name]
    return wb.records(
        MODELS[name],
        SPIN,
        {tuple(map(int, w)): tuple(map(F, x)) for w, x in raw.items()},
    )


def fingerprint(table):
    raw = {"".join(map(str, w)): v for w, v in table.items()}
    return hashlib.sha256(
        json.dumps(raw, default=str, sort_keys=True).encode()
    ).hexdigest()


def negatives(s, table):
    key = (1, 2, 3, 1, 2, 3)
    c, B = table[key]

    def reject(fn):
        try:
            fn()
        except (UnverifiedStep, ValueError):
            return
        raise AssertionError("Bad control accepted")

    reject(lambda: wb.bounds(s, {key: (c, B)}, WIDTHS))
    reject(lambda: wb.prepare(c, ((F(0),) * 6,) + B[1:], WIDTHS))
    reject(lambda: wb.prepare((*c[:4], 0, c[5]), B, WIDTHS))
    reject(lambda: wb.prepare(c, B, (0, 1, 1)))
    x, M = wb.prepare(c, B, WIDTHS)
    # On exactly this positive half label 1 is in the middle.
    reject(lambda: wb.evaluate(s, 1, 2, 0, x, M, F(1), F(1, 9), 19, 10))
    print("Five controls rejected", flush=True)


def check(name, table, refined):
    expected = (
        (1, 1, 1) if name == "equal" else tuple(F(t, 1874) for t in (1800, 1875, 1950))
    )
    s = lu.model(expected, SPIN, 184 if refined else 148)
    assert s.data.masses == expected == lu.example(name)[0].data.masses
    opts = {"order": 21, "parts": 12, "step": F(1, 11)} if refined else {}
    negatives(s, table)
    result = wb.bounds(s, table, WIDTHS, display=True, **opts)
    for key, n in vars(result).items():
        print(key, float(n) if isinstance(n, F) else n)
    assert result.sigma < F(11, 20)
    assert result.halves == 1458 and result.windows == 4374 and result.cells <= 58
    assert result.min_gap_ratio > F(".49")
    assert result.min_radius > F(".199") and result.max_radius < F(".87")
    assert result.max_turn_radius < F(".204")
    assert result.min_gap > F(".166")
    assert result.hill_fraction > F(".000004")
    assert result.min_half_time > F("1.81") and result.max_half_time < F("1.89")
    assert result.min_crossing_speed > F(".89")
    print(name, "refined" if refined else "primary", "passed", flush=True)
    return result


def main():
    if not __debug__:
        raise SystemExit("Enable assertions to run the checker")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--model", choices=sorted(MODELS))
    parser.add_argument(
        "--refine", action="store_true", help="Also check the finer mesh"
    )
    opts = parser.parse_args()
    for name in [opts.model] if opts.model else MODELS:
        table = proposals(name)
        print(name, "proposal hash", fingerprint(table), flush=True)
        check(name, table, False)
        if opts.refine:
            check(name, table, True)


if __name__ == "__main__":
    main()
