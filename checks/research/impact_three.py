"""Three physical records matching through 17, with energy or spin known.

Run python3 -B checks/research/impact_three.py from the project root to
generate and compare both Lean proof files. Use --out PATH to write
them to a separate directory. The untrusted proposals are rounded to
multiples of 2**-256. All acceptance tests use integers. Lean independently
checks the matrices, contraction tests and interval comparisons.
"""

import argparse
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

from impact_certificates import vector

# Use the previous interval implementation with fifteen columns instead
# of eleven. An isolated import keeps its original settings unchanged.
spec = spec_from_file_location("_fifteen_columns", Path(__file__).with_name("impact_root.py"))
boxes = module_from_spec(spec)
spec.loader.exec_module(boxes)
boxes.DIM = DIM = 15
check, Pair, Ball = boxes.check, boxes.Pair, boxes.Ball
UNIT, BITS, RADIUS = boxes.UNIT, boxes.BITS, boxes.RADIUS

SEEDS = (
    (15401141270630641344024108441840786293499219034698080633901062718739064482257,
     30802282541261282688048216883681572586998438069396161267802125437478128964515,
     4539827314491909615410533561760716319221225661481831447397657370579658930079,
     9079654628983819230821067123521432638442451322963662894795314741159317860159,
     106325460600253155748298549638082222461983019315354570257736321786356980667468,
     55599294384957416849834226906147577967181790489015953654970631197691118204138,
     53518596946586595781318748312727046764391968000106604281949340547319817449865,
     60553734521960137290091915232538980640308323643115388557320504543724287112428,
     8147347719103586785572171312609483670768222536411321747651342511761714637744,
     36595167521089147641556826646596064511937355094375688430146088108450688604662,
     12124778762561193671537190775372516304548989238951828336897738929943361713806,
     17243429798270893182455716388137508387134756838862555766493134955458171746746,
     5190334543705444713044937603617242296752005677126209408535654564505043656522,
     -100254172597954583502430963893338732118446689800097621159876540782290551877818,
     52655096523494734066580691928967307122863238910847134198610182234225494346497),
    (15048520446124670731411525457599799388265876085014903580960045466198607151601,
     30097040892249341462823050915199598776531752170029807161920090932397214303203,
     4740920415249930622504165291953318230570242370317658575401201201589117359960,
     9481840830499861245008330583906636461140484740635317150802402403178234719919,
     105886560104595241407796939827380950676676681173623333582834997359607365469275,
     55408621705767603204785128746136251293484551857320970650103919988144846567378,
     53764622909857048653960765165844309000547754599381083999879600756515797683086,
     60662607867697177982033852608763236160082147207128745651413693191017266277525,
     8209511641515980381014123163318104493853785295313866735624330385852450983046,
     20585743879673624430635527541099114370316820423921383573240980438359297827778,
     12847454974650993093212176546617785268434952025067905578266178956289329058763,
     19744622265883717315810005115572501550278734819298900879987521652259754104804,
     7005084330894189346558076351371249165749549178433662765245199601360853182657,
     -81929840114829327113286852046480614010604089465793715787046168502595599851192,
     56790761818095832495502041481834035728107444604526037867354157919353984478856),
)


def systems(x, keep):
    h, k, r, s, w, l, z, b, V, a, cusp, m, d, u, f = x
    g = h + Pair.literal(2)/9
    G = g - 2*cusp*a/(9 if keep else 1)
    R = V - g + G + 2*cusp*a
    C = l*l + 4*s
    D = u*u + 4*d
    first = boxes.signal(h, r, w, z, V, a, g, cusp, 9)
    second = boxes.signal(k, s, l, b, V, a, g, cusp, 9)
    third = boxes.signal(m, d, u, f, R, -a, G, cusp, 9)
    equations = [g*r-cusp*h, g*s-cusp*k, G*d-cusp*m, w*w+4*r-1,
                 4*C*C*C-81*(g-k)*(g-k), 4*D*D*D-81*(G-m)*(G-m), k-2*h]
    for other in (second, third):
        equations.extend(y-t for y, t in zip(first[:4], other[:4]))
    return equations + [first[-1] - second[-1], first[-1] - third[-1]]


def proof(keep):
    center = [x << (BITS-256) for x in SEEDS[0 if keep else 1]]
    diag = [[UNIT*int(i == j) for j in range(DIM)] for i in range(DIM)]
    base = systems(boxes.inputs(center, diag, 0), keep)
    check(len(base) == DIM+2, "row count")
    matrix = boxes.approximate_inverse([u.row for u in base[:DIM]])
    domain = boxes.inputs(center, matrix, RADIUS)
    out = systems(domain, keep)
    error = max(t.box.bound() for t in base[:DIM])
    contraction = max(
        sum((Ball(int(i == j)*UNIT)-x).bound() for j, x in enumerate(row.row))
        for i, row in enumerate(out[:DIM])
    )
    check(2*error < RADIUS and 2*contraction < UNIT, "contraction")
    for val, floor in zip(out[DIM:], (200, -175) if keep else (176, -101)):
        sep = val.box
        check(floor*UNIT < (sep.mid-sep.rad)*10**6 and
              (sep.mid+sep.rad)*10**6 < (floor+1)*UNIT, "separating term")
    print(f"center < 2^{error.bit_length()-BITS}, contraction < 2^{contraction.bit_length()-BITS}")
    print("differences at 18", *(t.box.mid/UNIT for t in out[DIM:]))
    return center, matrix


def certificate(side):
    head = "SameEnergy" if side else "SameSpin"
    sign = "true" if side else "false"
    ns = "ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Trio." + head
    center, matrix = proof(side)
    cols = "\n".join(
        f"theorem column{i} : ColumnOK plan (equations {sign}) {i} := by decide +kernel" for i in range(DIM)
    )
    names = ", ".join("column"+str(i) for i in range(DIM))
    rows = (",\n     ").join(vector(row, 5) for row in matrix)
    filename = "SpaceFlyoutCoulombImpactProgBoxClusterTrio" + head + ".lean"
    return filename, f"""module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterTrioDigits

/-! # {head} case, exact integer certificate for three orbits

Generated by impact_three.py. The input consists of a center,
a right preconditioner and two radii, all in units of 2^(-320).
Each column is checked independently to limit peak memory. -/

@[expose] public section
namespace {ns}

set_option Elab.async false
set_option maxRecDepth 8096
set_option maxHeartbeats 6500000

def plan : Plan 15 :=
  ⟨{vector(center,3)},
   ![{rows}],
   2^160, 2^192⟩

theorem domain : plan.Fits := by decide +kernel
theorem center : CenterOK plan (equations {sign}) := by decide +kernel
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
