"""Check the noise boundary for the two collision certificates.

Run python3 -B checks/research/impact_resolution.py. All decisions use
integer intervals. The in-kernel proofs use the generated plans directly.
"""
from impact_root import Pair, RADIUS, SEEDS, UNIT, check, inputs, proof, signal


def inside(box, lower):
    """Strictly inside the open interval in units of 10**(-15)."""
    return (lower*UNIT < (box.mid-box.rad)*10**15 and
            (box.mid+box.rad)*10**15 < (lower+1)*UNIT)


def compare(seed, branch, floor24, floor26):
    center, matrix = proof(seed, branch)
    h, k, r, s, w, other, z, b, speed, a, cusp = inputs(center, matrix, RADIUS)
    g = h+Pair.literal(2)/9
    first = signal(h, r, w, z, speed, a, g, cusp, count=13)
    second = signal(k, s, other, b, speed, a, g, cusp, count=13)
    check(len(first) == len(second) == 9, "expected even orders 10 through 26")
    even = [(x-y).box for x, y in zip(first, second)]
    check(all(abs(u.mid) <= u.rad for u in even[:-2]), "earlier even-order overlap")
    check(inside(even[-2], floor24), "leading term at 24")
    check(inside(even[-1], floor26), "next term at 26")
    check(floor26 > 0, "approach from above")
    check((floor24 < 0) == (branch == 1), "critical decision")
    check((1000*k-999*g).box.pos(), "second share")
    check((g-2*h).box.pos(), "first share")
    for box, correct in [(even[-2], floor24), (even[-1], floor26)]:
        for bad in [correct-1, correct+1, -correct-1]:
            check(not inside(box, bad), "accepted incorrect interval")
    print(f"  orders 24, 26 scaled by 10^15 have floors {floor24}, {floor26}")
    print("  at equality:", "shared record" if branch == 1 else "one sample separates")


if __name__ == "__main__":
    compare(SEEDS[0], 1, -2099150, 627491)
    compare(SEEDS[1], -1, 1423664, 540155)
    print("Both decisions checked. Twelve incorrect intervals rejected.")
