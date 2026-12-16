"""Simultaneous alternatives for two stopped-contact observations.

From the project root, run python3 -B checks/research/impact_clusters.py
to verify two proposals and compare the generated Lean files. Use
--out PATH in a fresh directory to produce them. Only integer and
rational arithmetic enter any acceptance test. Lean independently
checks the whole root argument and the physical conclusions.
"""

import argparse
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

from impact_certificates import vector

# Use the previous interval implementation with a variable number of columns instead
# of eleven. An isolated import keeps its original settings unchanged.
spec = spec_from_file_location("_clusters", Path(__file__).with_name("impact_root.py"))
boxes = module_from_spec(spec)
spec.loader.exec_module(boxes)
check, Pair, Ball = boxes.check, boxes.Pair, boxes.Ball
UNIT, BITS, RADIUS = boxes.UNIT, boxes.BITS, boxes.RADIUS

SEEDS = {
    5: (6658045131145681236855331637999554701563024118274332432268811080455004954296,
        40507051497681463386009249466193005690890409028741754057365776889490635991751,
        52091122386177859713398517828343273693764445316509109173145857009981413791413,
        85734932862379716529417499094585338256968564130231196496297534875858939804465,
        81039477042433609175540254609525200977744190917860792059242310841028168695972,
        16647127389747022343841606052746924973164179807128241398330306554882174944694,
        65924688873799918763102945078839980147456064279552614920713028374008858327866,
        62632227203540981857569337175416999302524293158726650766786580849624360725529,
        30737266658211720566855767950769993643368287896084346283954741549141055131761,
        -121535321393460923496499093690908272949401496197930357626964992428316123080575,
        63439884591832982194515034111604296043024461336631143395558811604219556986123,
        90196698655067029542412193634225120875194046378399009699215903203785061580440,
        11470923732372881110469997215280634046793438075271143053884102765596056520698,
        164322333263295204651318520133098920714689846593836465635328996043328434203434,
        60348262309005975853002080528663467961145187205163324434570983281468063024187,
        93172506003224059322373321293961144083123529994234415412399435345396063849850,
        83378197209710810353600829995893352582846964480514530199770385621990925277583,
        4430088953211909142145261479899578144828905253148785130997771474445795275910,
        66020240488658032211977214937174104738181915905403212193392192164133512885115,
        76347445801999129080713198872789480621252151922945843767513743869103054966557,
        15457487162258802907553771905610065710116415464137267995197978975768377141579,
        -150526348399033477151823193164896626306522352319653909900491889959538082335576,
        61165649725056476981174840282864470774336965767274458350023394845705873908021),
    3: (67159411757643393345671171305038986554896591106071527142885398724589615191163,
        29410541551932438535181839208736294119268129731852107175627793462881869181784,
        32394366315041918527503048589084391919863653490185139589302736365753409211570,
        71827411423046894994969133450288950125808836888529384786481909572127509230058,
        74310532067283529580999350804196302326686180556440339895694491404068299120485,
        68306339131140649844656987636150831397446990255770174358419940609616923021984,
        39562071813337890575624895542921039512698102299531970868478756074941899630256,
        127066340591693739738689019909452670859105795482975977371692983398586415265175,
        96879090320514186532662970589073416397052529163107435827173637488339003106828,
        -14855005452955884894564808924025648303255786227959463258924247872036025397825,
        54279358357211594277217458393578442701567491255489862696228970747095067959569,
        90571738317683905846571721211665488931780859783389607867258249490353503490903,
        88668038988687481627580881648148227830750092345999203499496091677182994600106,
        -36855387568134706285741881199823434612180400381590535690100149635910902768100,
        46202827485660379439940543988920481799387174278042175860469416377442772799281),
}


def models(x, n):
    a, W, speed = x[:3]
    g0 = x[3]
    for i, (g, share, w, z) in enumerate(zip(x[3::4], x[4::4], x[5::4], x[6::4])):
        A = a if i < (3 if n == 5 else 1) else -a
        V = speed + g - g0 + W*(a-A)
        yield g*share, W*share, w, z, V, A, g, W


def system(x, n):
    group = list(models(x, n))
    eq = []
    signals = []
    for d in group:
        H, r, w, _, _, _, g, _ = d
        sq = w*w+4*r
        eq.append(4*sq*sq*sq-81*(g-H)*(g-H))
        signals.append(boxes.signal(*d, 9 if n == 5 else 10))
    eq.append(x[3]-group[0][0]-Pair.literal(2)/9)
    eq.append(400*x[0]-(23 if n == 5 else 232))
    for other in signals[1:]:
        eq.extend(f-t for f, t in zip(signals[0][:-1], other[:-1]))
    return eq, group, [terms[-1] for terms in signals]


def proof(n):
    dim = boxes.DIM = 3+4*n
    center = [x << (BITS-256) for x in SEEDS[n]]
    diag = [[UNIT*int(i == j) for j in range(dim)] for i in range(dim)]
    base, _, _ = system(boxes.inputs(center, diag, 0), n)
    check(len(base) == dim, "row count")
    matrix = boxes.approximate_inverse([u.row for u in base])
    domain = boxes.inputs(center, matrix, RADIUS)
    out, blocks, terms = system(domain, n)
    error = max(t.box.bound() for t in base)
    contraction = max(
        sum((Ball(int(i == j)*UNIT)-x).bound() for j, x in enumerate(row.row))
        for i, row in enumerate(out)
    )
    check(2*error < RADIUS and 2*contraction < UNIT, "contraction")
    records = []
    for i, (H, r, w, z, V, A, g, W) in enumerate(blocks):
        share = domain[4+4*i]
        E = 5*W*A/9+V/2-g
        mass = share*(-share+1)*(-share+1)*r
        sq = w*w+4*r
        for value in (H, g-H, W, V, -z*z+1, -E):
            check(value.box.pos(), "physical")
        term = terms[i]
        for ej, vj, mj, sj, tj in records:
            for diff in (E-ej, V-vj, mass*sj-mj*sq, term-tj):
                check(abs(diff.box.mid) > diff.box.rad, "separation")
        records.append((E, V, mass, sq, term))
    print(f"branches {n}, center < 2^{error.bit_length()-BITS}, "
          f"contraction < 2^{contraction.bit_length()-BITS}")
    for E, V, mass, sq, term in records:
        print("E, spin², normalized product, next (display only)",
              *(t.box.mid/UNIT for t in (E, V)), mass.box.mid/sq.box.mid,
              term.box.mid/UNIT)
    return center, matrix


def certificate(n):
    head, width, changes, anchor = ("Five", 4, 3, 23) if n == 5 else ("Three", 5, 1, 232)
    ns = "ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Program.ProofBox.Cluster.Batch." + head
    center, matrix = proof(n)
    dim = len(center)
    cols = "\n".join(
        f"theorem column{i} : Checked plan (equations spec) {i} := by decide +kernel"
        for i in range(dim)
    )
    comps = "\n".join(
        f"theorem pairs{i} : comparisons spec plan.region {i} := by decide +kernel"
        for i in range(n)
    )
    names = ", ".join("column"+str(i) for i in range(dim))
    pairs = ", ".join("pairs"+str(i) for i in range(n))
    rows = (",\n     ").join(vector(row, 5) for row in matrix)
    filename = "SpaceFlyoutCoulombImpactProgBoxClusterBatch" + head + ".lean"
    return filename, f"""module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterBatchPass

/-! # {head} different physical systems at the same stopped contact

Generated by impact_clusters.py. All dyadic data have scale 2^(-320).
The numerical proof uses kernel reduction with one column per test. -/

@[expose] public section
namespace {ns}

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 12500000

abbrev spec : Layout :=
  ⟨{n-1}, {width}, by decide, fun i => decide ({changes} ≤ i.val), {anchor}, by decide⟩

def plan : Plan spec.dim :=
  ⟨{vector(center,3)},
   ![{rows}],
   2^160, 2^192⟩

theorem domain : plan.Fits := by decide +kernel
theorem center : CenterOK plan (equations spec) := by decide +kernel
theorem valid : physical spec plan.region := by decide +kernel

{comps}

{cols}

theorem accepted : Pass spec plan := by
  refine ⟨domain,center,?_,valid,?_⟩
  · change ∀ i : Fin {dim}, Checked plan (equations spec) i
    simp only [Fin.forall_fin_succ]
    exact ⟨{names},\n      fun i => Fin.elim0 i⟩
  change ∀ i : Fin {n}, comparisons spec plan.region i
  simp only [Fin.forall_fin_succ]
  exact ⟨{pairs}, fun i => Fin.elim0 i⟩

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
    for case in (3, 5):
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
