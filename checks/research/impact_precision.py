"""Independent interval checks of the two examples with different energies.

Requires impact_unknown.py, impact_certificates.py and impact_root.py
beside this file. All bounds use integer arithmetic.
"""
from impact_unknown import RADIUS, UNIT, boxes, check, proof, values


def encloses(box, floor, factor):
    return (floor*UNIT < (box.mid-box.rad)*factor and
            (box.mid+box.rad)*factor < (floor+1)*UNIT)


def verify(opposite, expected):
    center, matrix = proof(opposite)
    domain = boxes.inputs(center, matrix, RADIUS)
    h, k, r, s, w, other, z, b, speed, a, cusp, g2 = domain
    g, speed2, e1, e2 = values(domain)
    first = boxes.signal(h, r, w, z, speed, a, g, cusp, count=14)
    second = boxes.signal(k, s, other, b, speed2, -a, g2, cusp, count=14)
    check(len(first) == len(second) == 10, "even orders 10 through 28")
    diffs = [(x-y).box for x, y in zip(first, second)]
    check(all(abs(v.mid) <= v.rad for v in diffs[:-2]), "agreement intervals")
    check((10*(e2-e1)-1).box.pos(), "energy difference")
    check((speed-speed2).box.pos(), "spin ordering")
    for box, floor, factor in zip(
        [e1.box, e2.box, *diffs[-2:]], expected, [10**6, 10**6, 10**15, 10**15],
        strict=True
    ):
        check(encloses(box, floor, factor), "declared interval")
        for wrong in [floor-1, floor+1, -floor-1]:
            check(not encloses(box, wrong, factor), "incorrect interval")
    check(expected[-1] < 0, "negative correction")
    check((expected[-2] < 0) == opposite, "critical branch")
    print("energy floors at 10^6 and difference floors at 10^15:", expected)
    print("at equality:", "endpoint separates" if opposite else "shared measurement")


if __name__ == "__main__":
    verify(True, [-104521, 2195, -1288718, -797455])
    verify(False, [-690903, -532378, 173867261744, -41725103])
    print("Both examples checked. Rejected 24 incorrect intervals.")
