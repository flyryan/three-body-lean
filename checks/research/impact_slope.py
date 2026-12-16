"""An order-18 tie with fixed masses and a positive size derivative.

Run python3 -B checks/research/impact_slope.py. This checks the nonlinear
root and compares the generated Lean proof byte for byte. An explicit
--out DIR writes a new copy instead. The search seed is in units of
2**-256. The subsequent calculation uses integers and rationals only.
The mass ratio m2:m3 is 41:59. The coordinates are h, Lambda, z, z',
V, a, p, y and y' in the normalized contact variables.
"""

import argparse
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

from impact_certificates import vector

# Use the previous interval implementation with nine columns instead
# of eleven. An isolated import keeps its original settings unchanged.
spec = spec_from_file_location("_nine_columns", Path(__file__).with_name("impact_root.py"))
boxes = module_from_spec(spec)
spec.loader.exec_module(boxes)
boxes.DIM = DIM = 9
check, Pair, Ball = boxes.check, boxes.Pair, boxes.Ball
UNIT, BITS, RADIUS = boxes.UNIT, boxes.BITS, boxes.RADIUS

SEED = (
    2085305701117719340864401613113305426387255614949552691403514140303546716575420,
    28355736364725295538304090616994060430965025844715215876163090542297794213007,
    21696078113379699374905880718906128555288693681917366683502943231280909688012,
    2028824227596987596468372584907022811614701264371760062081570823330360435230,
    1356411936846163599675369096168161864580392811239120098644463507939072549594648,
    219035183642475477172318755191232155919359466411107052130503427238808223115725,
    13057585224681427759622021558715975861336423926419988808300927641129094681442,
    6600317875690225893679047243306000438676938257383038383335962829634784100467,
    5745533985532420229264751058983256781793518887622970413030908158761770502424,
)
FLOORS = [18009051523, 244884918, 187370987, 17521267, 11714202116, 1891624765, 112767506, 57001457, 49619399]
LAST = -2933469638069


def signal(h, r, w, z, V, a, g, cusp, p, y, count=19):
    """Use all orders in cube-root time, including odd terms."""
    zero = Pair.literal(0)
    rows = {key: [zero]*(count+1) for key in "abcdefghijpKLRSTUFMV"}
    for key in "acpTF":
        rows[key][0] = Pair.literal(1)
    rows["b"][0] = z

    def old(key, delay=0):
        return rows[key][j-delay] if delay <= j else zero

    def save(key, value):
        rows[key][j] = value

    def conv(keys, adjust=False):
        c,d = keys
        return sum(((2*n+i if adjust else 1) * rows[c][i] * rows[d][j-i]
                    for i in range(1,j)), zero)

    for j in range(1, count+1):
        n = j
        save("L", -9*h*old("V",4))
        save("R", -9*g*r*old("V",8))
        save("S", -9*g*old("F",6))
        save("h", 2*(conv("Kd")+conv("Le"))/(n+2))
        save("i", zero if n == 2 else
             (conv("Kf")+conv("Lg")+conv("Rd")+conv("Se"))/(n-2))
        save("j", 9*V if n == 6 else 2*(conv("Rf")+conv("Sg"))/(n-6))
        save("M", conv("ap",True)/n - 9*h*(old("F",6)-w*old("V",6)))
        rhs = old("h")+old("M")+conv("Ka")+old("L")*z+conv("Lb")
        save("a", a if n == 2 else 2*rhs/(n*(n+1)-6))
        save("d", old("a")*n/2)
        save("p", -(3*n*old("a")+conv("ap",True))/(2*n))
        save("K", 3*old("a")+old("M"))
        save("e", (old("i")+old("K")*z+conv("Kb")+old("L")+conv("Lc"))/(n+1))
        save("f", 3*y if n == 3 else (old("i")+old("R")+conv("Ra")+old("S")*z+conv("Sb"))/(n-3))
        save("g", 3*p if n == 3 else (old("j")+old("R")*z+conv("Rb")+old("S")+conv("Sc"))/(n-3))
        save("b", (old("e")+old("f"))/n)
        save("c", 2*old("g")/n)
        save("T", old("c")+r*old("a",4))
        save("U", 2*old("b",2)-w*old("a",4))
        save("F", -(3*n*old("T")+conv("TF",True)+r*conv("UV",True))/(2*n))
        save("V", -(3*n*old("U")+conv("TV",True)+conv("UF",True)
                    -w*conv("UV",True))/(2*n))
    return [rows["c"][i]+cusp*rows["a"][i-4] for i in (10,12,13,14,15,16,17,18,19)]


def system(x):
    h, cusp, z, t, V, a, p, y, y1 = x
    g = h + Pair.literal(2)/9
    r = Pair.literal(2419)/10000
    w = -Pair.literal(9)/50
    u = signal(h, r, w, z, V, a, g, cusp, p, y)
    v = signal(h, r, w, t, V+2*cusp*a, -a, g, cusp, p, y1)
    return [g*r-cusp*h] + [a-b for a, b in zip(u, v)]


def enclosed(y, scale, k):
    return k*UNIT < scale*(y.mid-y.rad) and scale*(y.mid+y.rad) < (k+1)*UNIT


def proof():
    center = [x << (BITS-256) for x in SEED]
    diag = [[UNIT*int(i == j) for j in range(DIM)] for i in range(DIM)]
    base = system(boxes.inputs(center, diag, 0))
    check(len(base) == DIM+1, "row count")
    matrix = boxes.approximate_inverse([u.row for u in base[:DIM]])
    domain = boxes.inputs(center, matrix, RADIUS)
    out = system(domain)
    error = max(t.box.bound() for t in base[:DIM])
    contraction = max(
        sum((Ball(int(i == j)*UNIT)-x).bound() for j, x in enumerate(row.row))
        for i, row in enumerate(out[:DIM])
    )
    check(2*error < RADIUS and 2*contraction < UNIT, "contraction")
    check(all(enclosed(p.box, 10**9, a) for p, a in zip(domain, FLOORS)), "root bounds")
    check(enclosed(out[-1].box, 10**15, LAST), "order 19")
    h, cusp, z, t, V, a, p, y, y1 = domain
    g = h + Pair.literal(2)/9
    E, F = 5*cusp*a/9 + V/2 - g, (V+2*cusp*a)/2 - 5*cusp*a/9 - g
    check((-E).box.pos() and (E-F).box.pos(), "energy order")
    check(p.box.pos(), "positive size rate")
    for angle, total, along in [(z, V, y), (t, V+2*cusp*a, y1)]:
        Gram = (Pair.literal(1)-angle*angle)*(total-p*p)-(along-angle*p)*(along-angle*p)
        check((total-p*p).box.pos() and Gram.box.pos(), "spatial feasibility")
    print(f"center < 2^{error.bit_length()-BITS}, contraction < 2^{contraction.bit_length()-BITS}")
    print(f"energies near {E.box.mid/UNIT:.12g} and {F.box.mid/UNIT:.12g}")
    print(f"c19 difference in ({LAST}, {LAST+1})/10^15")
    return center, matrix


def certificate():
    ns = "ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Slope"
    center, matrix = proof()
    cols = "\n".join(
        f"theorem column{i} : ColumnOK plan equations {i} := by decide +kernel" for i in range(DIM)
    )
    names = ", ".join("column"+str(i) for i in range(DIM))
    rows = (",\n     ").join(vector(row, 5) for row in matrix)
    filename = "SpaceFlyoutCoulombImpactProgBoxClusterSlopeProof.lean"
    return filename, f"""module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterSlopeDigits

/-! # The matching first eighteen orders with unchanged masses

Generated by impact_slope.py. Integer centers, radii and matrix entries
are expressed in units of 2^(-320). -/

@[expose] public section
namespace {ns}

set_option Elab.async false
set_option maxRecDepth 8096
set_option maxHeartbeats 15000000

def plan : Plan 9 :=
  ⟨{vector(center,3)},
   ![{rows}],
   2^160, 2^192⟩

theorem domain : plan.Fits := by decide +kernel
theorem center : CenterOK plan equations := by decide +kernel
theorem margins : Margins plan := by decide +kernel

{cols}

theorem accepted : Pass plan := by
  refine ⟨domain,center,?_,margins⟩
  simp only [Fin.forall_fin_succ]
  exact ⟨{names}, fun i => Fin.elim0 i⟩

theorem exists_root : ∃ x, Root x := find_root accepted

end {ns}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--check", type=Path)
    args = parser.parse_args()
    if args.out and args.check:
        parser.error("use a single mode")
    base = Path(__file__).resolve()
    default = next((p/"ThreeBody" for p in base.parents if (p/"ThreeBody").is_dir()), None)
    if not (default or args.check or args.out):
        parser.error("pass --check with the ThreeBody directory")
    name, src = certificate()
    if args.out:
        args.out.mkdir(exist_ok=True, parents=True)
        with (args.out/name).open("xb") as dst:
            dst.write(src.encode())
        print("wrote", name)
    else:
        if ((args.check or default)/name).read_bytes() != src.encode():
            raise ArithmeticError("file mismatch: " + name)
        print("exact source match", name)


if __name__ == "__main__":
    main()
