import ThreeBody.SpaceFlyoutReduceSeal
open ThreeBody.Space ThreeBody.Space.Tidal.Shooting.Wave
open Sparse Numerical
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

def emit (s : String) (g : Jet) : IO Unit := do
  IO.println s!"jet {s} {g.error.num} {g.error.den}"
  for b in g.series.data do
    IO.println s!"row {b.order}"
    for r in b.row.data do
      let t := r.mode
      IO.println s!"{t.a} {t.b} {t.c} {t.d} {t.e} {t.k} {t.i.toNat} {r.coeff.num} {r.coeff.den}"

def main (args : List String) : IO Unit := do
  let some n := args.head?.bind String.toNat? | throw <| IO.userError "order"
  let C : Config := ⟨⟨1,1⟩,n⟩
  let g := Jet.ratio C
  emit "ratio" g
  for (sign,a) in [("lo",Jet.rat 1 - g),("hi",Jet.rat 1 + g)] do
    emit (sign++"Base") a
    let D := Jet.normSix C a
    emit (sign++"Norm") D
    let q := Jet.improve C D (n.log2+1)
    emit (sign++"Root") (Jet.pure q)
    let r := Jet.residual C a q
    emit (sign++"Res") r
    emit (sign++"Sq") (Jet.sqr C (Jet.pure q))
    let some d := Jet.attempt C a q | throw <| IO.userError "branch"
    emit (sign++"Force") d
  let some h := Exterior.construct C | throw <| IO.userError "exterior"
  emit "F" h.F
  emit "G" h.G
  let some v := Rates.build C | throw <| IO.userError "rates"
  emit "torque" v.force
  let P := Propose.make C v
  emit "poly" (Jet.pure P)
  emit "compress" (Jet.pure (compress P))
  for (key,j) in [("turn",Axis.turn),("work",.work),("left",.left),("right",.right),
      ("barLeft",.barLeft),("barRight",.barRight),("range",.range),("pace",.pace)] do
    emit key (v.component j)
    emit ("d"++key) (Jet.pure (P.diff j))
    emit ("u"++key) (Jet.mul C (Jet.pure (P.diff j)) (v.component j))
  emit "correction" (Jet.pure P.correction)
  emit "rem" (P.residual C v)
  let some d := verify C P | throw <| IO.userError "residual"
  emit "cost" ⟨0,tailCost C d⟩
  IO.println "end"
