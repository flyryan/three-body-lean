"""Resolve two launches a distance 2^-90 apart despite six gross outliers.

Run from the repository root. Use a fresh directory for a clean
reproduction. Repeated runs recheck every existing witness by default.
The hidden multiplier is held out of all inputs to the inverse solver.
"""

import argparse
import subprocess
import sys
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

from ribbon_reader_check import check, rows

HERE = Path(__file__).resolve().parent
SPACE = HERE.parent.parent
TABLE = []
LEAN = ["lake", "env", "lean"]
RHO = F(1, 2**168)
OUTS = [2, 3, 6, 7, 11, 12]
TRUTH = F(17, 29)
NEAR = TRUTH + F(1, 2**90)
TAGS = ["first", "second"]


def logprint(*args):
    print(*args, flush=True)


def lean(mod, args, output, ok=True):
    flags = {"reference": ["reference"], "cached": ["--cached"], "direct": []}[mod]
    cmd = [
        *LEAN,
        "-DwarningAsError=true",
        "--run",
        SPACE / "RunRefine.lean",
        *flags,
        *args,
    ]
    with open(output.with_suffix(".trace"), "w") as fh:
        p = subprocess.run(
            cmd, check=False, cwd=SPACE, stdout=subprocess.PIPE, stderr=fh, text=True
        )
    output.write_text(p.stdout)
    check(
        (p.returncode == 0) == ok,
        f"{mod} status {p.returncode}, see {output}.trace and {output}",
    )
    return p.stdout.splitlines()


def ref(base, x, b):
    head = base.with_suffix(".key")
    if not head.exists():
        logprint("computing new physical reference", base.name, x, b)
        cmd = [sys.executable, "-B", HERE / "ribbon_reference.py", base, str(x), str(b)]
        with open(base.with_suffix(".build"), "w") as out:
            subprocess.run(
                cmd, cwd=SPACE, stdout=out, stderr=subprocess.STDOUT, check=True
            )
    check(head.read_text().split() == [str(x), str(b)], "reference collision")
    target = base.with_suffix(".ref")
    logprint("checking witness", base.name)
    ll = lean("reference", [base], target)
    check(ll[0].split() == ["reference", str(x), str(b)] and len(ll) == 15, "header")
    check([row.split()[0] for row in ll[1:]] == list(map(str, range(14))), "row index")
    return target, [F(row.split()[1]) for row in ll[1:]]


def value(c, x):
    out = F(0)
    for v in reversed(c):
        out = out * x + v
    return out


def root(i, j, f, n):
    # Reconstruct a pair reading from its integer polynomial, independently
    # of the Lean decoder. The coefficient of degree two cancels identically.
    p, q = TABLE[i], TABLE[j]
    P = [q[2] * a - p[2] * b for a, b in zip(p, q)]
    check(P[2] == 0 and P[1] != 0, "expected combination")
    g = (q[2] * f[i] - p[2] * f[j]) * 2**96
    left, right = F(-1), F(1)
    for _ in range(n):
        mid = (left + right) / 2
        if (g - value(P, mid)) * P[1] >= 0:
            left = mid
        else:
            right = mid
    return left + right


def independent(f, mode, depth):
    if mode != "six":
        _, i, j = mode.split()
        return root(int(i), int(j), f, depth)
    estimates = [[F(2)] * 14 for _ in range(14)]
    for i, j in combinations(range(14), 2):
        estimates[i][j] = estimates[j][i] = root(i, j, f, depth)
    return sorted(sorted(row)[6] for row in estimates)[6]


def inverse(work, tag, mode, x, cache):
    _, plain = cache[(x, 168)]
    f = plain.copy()
    for j in OUTS:
        f[j] = F((-1) ** j * (12345 + j))
    observation = work / (tag + ".measure")
    observation.write_text(mode + "\n" + str(RHO) + "\n" + " ".join(map(str, f)) + "\n")
    p = independent(f, mode, 72)
    chain = []
    history = []
    for step in range(3):
        depth = 60 + step * 21
        lines = lean("cached", [observation, *chain], work / f"{tag}-{step}.out")
        check(len(lines) == step + 3, "row count")
        _, b, r = lines[-3].split()
        check(int(b) == depth and F(r) == p, "estimator mismatch with exact arithmetic")
        _, a, c, d = lines[-2].split()
        low, high, err = map(F, (a, c, d))
        check(
            err == F(1, 2**depth) + 75012032 * RHO
            and low == max(-2, p - err)
            and high == min(2, p + err),
            "price",
        )
        check(low <= x <= high, "hidden multiplier excluded")
        history.append((low, high))
        _, a, c = lines[-1].split()
        anchor = max(-2, min(2, p))
        check(F(a) == anchor and int(c) == depth + 51, "anchor request")
        logprint(tag, depth, "error", float(abs(p - x)), "bound", float(err))
        if step == 2:
            break
        key = (anchor, int(c))
        if key not in cache:
            cache[key] = ref(work / ("anchor" + str(len(cache) - 2)), *key)
        route, cal = cache[key]
        chain.append(route)
        adjusted = [
            y - r + value(row, anchor / 2) / 2**96 for y, r, row in zip(f, cal, TABLE)
        ]
        p = independent(adjusted, mode, depth + 25)
    # Corruption checks. No silent use of readings at a different anchor.
    if tag == "first":
        lean("cached", [observation, chain[1]], work / "order.bad", False)
        lean(
            "cached",
            [observation, cache[(NEAR, 168)][0]],
            work / "multiplier.bad",
            False,
        )
        bad = work / "bad.measure"
        bad.write_text(observation.read_text().replace(mode, "pair 0 0", 1))
        lean("cached", [bad], work / "pair.bad", False)
    return history


def mixed_choice(f, labels, depth):
    index = len(labels) // 2 - 1
    estimates = {}
    for i, j in combinations(labels, 2):
        estimates[i, j] = estimates[j, i] = root(i, j, f, depth)
    votes = [sorted(estimates.get((i, j), F(2)) for j in labels)[index] for i in labels]
    return sorted(votes)[index]


def mixed_trials(work, cache):
    """Use the maximum number of unmarked errors at each retained count."""
    reliable = [i for i in range(14) if i not in OUTS]
    all_gaps = []
    for count in range(2, 15):
        wrong = (count - 2) // 2
        keep = reliable[: count - wrong] + OUTS[:wrong]
        check(len(keep) == count, "label count")
        spans = []
        for tag, x in zip(TAGS, (TRUTH, NEAR)):
            _, plain = cache[(x, 168)]
            f = plain.copy()
            for j in OUTS:
                f[j] = F((-1) ** j * (12345 + j))
            name = f"{tag}-mixed-{count:02d}"
            file = work / (name + ".measure")
            cells = [str(v) if i in keep else "?" for i, v in enumerate(f)]
            file.write_text("mixed\n" + str(RHO) + "\n" + " ".join(cells) + "\n")
            p = mixed_choice(f, keep, 72)
            history = [p]
            chain = []
            for b in (60, 81):
                anchor = max(-2, min(2, p))
                key = (anchor, b + 51)
                if key not in cache:
                    cache[key] = ref(work / ("anchor" + str(len(cache) - 2)), *key)
                output, cal = cache[key]
                chain.append(output)
                y = [
                    v - r + value(row, anchor / 2) / 2**96
                    for v, r, row in zip(f, cal, TABLE)
                ]
                p = mixed_choice(y, keep, b + 25)
                history.append(p)
            reply = lean("cached", [file, *chain], work / (name + ".out"))
            check(len(reply) == 5, "shape of reply")
            for i, (estimate, row) in enumerate(zip(history, reply[:3])):
                kind, bits, raw = row.split()
                depth = 60 + 21 * i
                check(
                    kind == "estimate" and int(bits) == depth and F(raw) == estimate,
                    "stage estimate",
                )
                check(
                    abs(x - estimate) <= F(1, 2**depth) + 75012032 * RHO,
                    "true value excluded",
                )
            lo, hi, d = map(F, reply[-2].split()[1:])
            check(
                d == F(1, 2**102) + 75012032 * RHO and (lo, hi) == (p - d, p + d),
                "final interval",
            )
            spans.append((lo, hi))
        gap = spans[1][0] - spans[0][1]
        check(gap > F(8, 10**28), "switching to partial input lost the gap")
        logprint("PASS mixed", count, "retained", wrong, "wrong, gap", float(gap))
        all_gaps.append(gap)
    logprint("PASS all 26 partial trials, minimum gap", float(min(all_gaps)))


def faults(work):
    tag = work / "negative"
    q = work / "first"
    obs = q.with_suffix(".measure")
    trial = tag.with_suffix(".measure")
    anchor = (work / "anchor0.ref").read_text().splitlines()
    tmp = tag.with_suffix(".ref")
    tests = 0

    def expect(mod, args, needle):
        nonlocal tests
        out = work / f"mutate{tests:02d}.out"
        lean(mod, args, out, False)
        check(needle in out.with_suffix(".trace").read_text(), needle)
        tests += 1

    for mode, row, error in [
        ("mixed", ["?"] * 14, "two or more"),
        ("mixed", ["0"] + ["?"] * 13, "two or more"),
        ("mixed", ["0"] * 13, "fourteen slots"),
        ("mixed", ["0"] * 15, "fourteen slots"),
        ("mixed", ["0/0"] + ["0"] * 13, "zero denominator"),
        ("pair 1 1", ["0"] * 14, "duplicate slot"),
        ("six", ["?"] * 14, "expected integer"),
    ]:
        trial.write_text(mode + "\n0\n" + " ".join(row) + "\n")
        expect("cached", [trial], error)
    for i, v, error in [
        (0, "reference 0 111", "wrong multiplier"),
        (0, anchor[0].rsplit(" ", 1)[0] + " 112", "precision"),
        (6, "0 0", "wrong slot"),
        (7, "7", "malformed"),
        (len(anchor), "14 0", "trailing reference"),
    ]:
        lines = anchor.copy()
        lines[i : i + 1] = [v]
        tmp.write_text("\n".join(lines) + "\n")
        expect("cached", [obs, tmp], error)
    with q.with_suffix(".wtn").open() as fp:
        panel = [next(fp) for _ in range(13)]
    key = tag.with_suffix(".key")
    visits = tag.with_suffix(".visits")
    poly = tag.with_suffix(".wtn")
    key.write_text(q.with_suffix(".key").read_text())
    marks = q.with_suffix(".visits").read_text()
    visits.write_text(marks.replace("7 12\n", "7 13\n", 1))
    poly.write_text("".join(panel))
    expect("reference", [tag], "incorrect range")
    visits.write_text(marks)
    expect("reference", [tag], "missing events")
    poly.write_text("".join(panel + panel))
    expect("reference", [tag], "rejected panel 1")
    key.write_text("3 111\n")
    expect("reference", [tag], "invalid parameters")
    expect("direct", [obs, work / "second"], "wrong multiplier")
    expect("direct", [obs, work / "anchor1"], "wrong multiplier")
    logprint("PASS", tests, "rejected input changes")


def main():
    p = argparse.ArgumentParser()
    p.add_argument("work", type=Path)
    p.add_argument("--pair", action="store_true")
    p.add_argument(
        "--mixed",
        action="store_true",
        help="check all retained counts at maximal corruption",
    )
    p.add_argument(
        "--faults",
        action="store_true",
        help="try malformed data and incorrect physical inputs",
    )
    p.add_argument("table", type=Path)
    p.add_argument(
        "--local-lean",
        action="store_true",
        help="Use lean directly from an initialized Lake environment",
    )
    p.add_argument(
        "--direct",
        action="store_true",
        help="also check a two-step recovery directly from its polynomial files",
    )
    a = p.parse_args()
    TABLE.extend(c for c, _ in rows(a.table))
    if a.local_lean:
        LEAN[:] = ["lean"]
    work = a.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    cache = {(x, 168): ref(work / tag, x, 168) for tag, x in zip(TAGS, (TRUTH, NEAR))}
    for mode in ["six", "pair 0 1"] if a.pair else ["six"]:
        logprint("mode", mode)
        left, right = [
            inverse(work, tag if mode == "six" else "pair" + tag, mode, x, cache)
            for tag, x in zip(TAGS, (TRUTH, NEAR))
        ]
        for d in range(2):
            check(
                max(left[d][0], right[d][0]) <= min(left[d][1], right[d][1]),
                "prematurely separated",
            )
        check(left[-1][1] < right[-1][0], "not separated")
        logprint(
            "PASS",
            mode,
            "launch gap",
            NEAR - TRUTH,
            "certified interval gap",
            float(right[-1][0] - left[-1][1]),
        )
    if a.mixed:
        mixed_trials(work, cache)
    if a.faults:
        faults(work)
    if a.direct:
        result = lean(
            "direct",
            [work / "first.measure", work / "anchor0", work / "anchor1"],
            work / "direct.out",
        )
        check(
            result == (work / "first-2.out").read_text().splitlines(),
            "cached outcome disagrees with direct replay",
        )
        logprint(
            "PASS labels, queries and both physical references checked in the same process"
        )
    logprint("distinct new anchors", len(cache) - 2)


if __name__ == "__main__":
    main()
