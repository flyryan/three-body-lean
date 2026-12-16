"""Two collision records agreeing through order 25 with unknown totals.

Run python3 -B checks/research/impact_unknown.py from the project root to
regenerate and compare both Lean modules. With --out choose a separate
directory to write the proposals. The seeds are guesses in units of
2**-256. No floating-point number is used for a proof or decision.
Both matrices and all signs are checked again by Lean kernel reduction.
"""

import argparse
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

from impact_certificates import vector

# Use the previous interval implementation with twelve columns instead
# of eleven. An isolated import keeps its original settings unchanged.
spec = spec_from_file_location("_twelve_columns", Path(__file__).with_name("impact_root.py"))
boxes = module_from_spec(spec)
spec.loader.exec_module(boxes)
boxes.DIM = DIM = 12
check, Pair, Ball = boxes.check, boxes.Pair, boxes.Ball
UNIT, BITS, RADIUS = boxes.UNIT, boxes.BITS, boxes.RADIUS

SEEDS = (
    (148779613013612729505434654615517916272279573722186594186709599284244364,
     162725096954657248564939048084481725085325575366854971179642222452506220027,
     58588741837968713902675773763277727591570781585028416776855631863159634,
     2267068547409738455963503769931038823381136601800709238109884203636048242059,
     115791972059773229699310923345816725219409415939131383010205882980567200402895,
     904254703221819455830725980581767121208103401902164535287521669285750006043,
     57608483484051010770072245652137462543746338273110445476713930880166318767153,
     50654088924745112795322051373534391662484441950903780565071733819673414928878,
     25804261153018100697240070400624157136864471718948051397573075750182015653691,
     14952893440044602955138102283471143249496275295658291506614573847098715583910,
     10133037138973471107972135640168082543197186874400445030717660449671180742810,
     727326684836489449725840534210396459301901674459018639521127766119597064548),
    (83371415406414758510760463027956109396762074726559973733121438890341636228847,
     52818406051813365861575290259074986974739792879095632418125085196704233856564,
     28603747330176786211402219886716231342530574013604100540435730369741702936181,
     24886172447842935728948719628332180960042763611359402706621521697634114091907,
     12627639384805692005498641048025976811832445694402350656926531318151474142712,
     46804313945778831900456549615276528918728074914555592102052656228041627447140,
     -24414497726711542501702877900646239753812807577004251253950210278150106993645,
     3964889658281295431952952796047011841304591923822058044142215824937179614659,
     93476407060469567727446629178159464121276792908376896931190291449185191349709,
     -98201079068610023130940932530578434260653416573544828215838898762590341491277,
     37431946745559618978577373847888761746615339731829800252580422736377980545798,
     79445554219334800541209079227423359257052151063406633634989948049226583778174)
)


def values(x):
    h, k, r, s, w, l, z, b, V, a, cusp, g2 = x
    g = h + Pair.literal(2)/9
    V2 = V - g + g2 + 2*cusp*a
    return g, V2, 5*cusp*a/9 + V/2 - g, -5*cusp*a/9 + V2/2 - g2


def system(x):
    h, k, r, s, w, l, z, b, V, a, cusp, g2 = x
    g, V2, _, _ = values(x)
    C = l*l + 4*s
    u = boxes.signal(h, r, w, z, V, a, g, cusp, 13)
    v = boxes.signal(k, s, l, b, V2, -a, g2, cusp, 13)
    equations = [g*r-cusp*h, g2*s-cusp*k, w*w+4*r-1, 4*C*C*C-81*(g2-k)*(g2-k)]
    return equations + [a-b for a, b in zip(u, v)]


def proof(opposite):
    center = [x << (BITS-256) for x in SEEDS[0 if opposite else 1]]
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
    h, k, r, s, w, l, z, b, V, a, cusp, g2 = domain
    g, V2, E, F = values(domain)
    for t in (h, k, g2-k, g-h, cusp, -z*z+1, -b*b+1, V, V2, -E, F if opposite else -F):
        check(t.box.pos(), "physical bounds")
    sep = out[-1].box
    floor = -1288718 if opposite else 173867261744
    check(floor*UNIT < (sep.mid-sep.rad)*10**15 and
          (sep.mid+sep.rad)*10**15 < (floor+1)*UNIT, "separating term")
    print(f"center < 2^{error.bit_length()-BITS}, contraction < 2^{contraction.bit_length()-BITS}")
    print(f"energy {E.box.mid/UNIT:.12g} and {F.box.mid/UNIT:.12g}, c26 gap {sep.mid/UNIT:.12g}")
    return center, matrix


def certificate(side):
    head = "Opposite" if side else "Comparable"
    sign = "true" if side else "false"
    ns = "ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Free." + head
    center, matrix = proof(side)
    cols = "\n".join(
        f"theorem column{i} : ColumnOK plan equations {i} := by decide +kernel" for i in range(12)
    )
    names = ", ".join("column"+str(i) for i in range(12))
    rows = (",\n     ").join(vector(row, 5) for row in matrix)
    filename = "SpaceFlyoutCoulombImpactProgBoxFree" + head + ".lean"
    return filename, f"""module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxFreeDigits

/-! # {head} case, exact integer certificate for order 25

Generated by impact_unknown.py. The input consists of a center,
a right preconditioner and two radii, all in units of 2^(-320).
Each column is checked independently to limit peak memory. -/

@[expose] public section
namespace {ns}

set_option Elab.async false
set_option maxRecDepth 8096
set_option maxHeartbeats 6500000

def plan : Plan 12 :=
  ⟨{vector(center,3)},
   ![{rows}],
   2^160, 2^192⟩

theorem domain : plan.Fits := by decide +kernel
theorem center : CenterOK plan equations := by decide +kernel
theorem gap : Margins plan {sign} := by decide +kernel

{cols}

theorem accepted : Pass plan {sign} := by
  refine ⟨domain,center,?_,gap⟩
  simp only [Fin.forall_fin_succ]
  exact ⟨{names},\n    fun i => Fin.elim0 i⟩

theorem exists_root : ∃ x, Root {sign} x := find_root accepted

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
    for case in (True, False):
        name, src = certificate(case)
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
