import ThreeBody.SpaceFlyoutReduceBinder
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

/-! Supply polynomial proposals only. Any choice of this untrusted partition
is harmless, since each piece and its contribution is independently checked. -/
def width : ℕ → ℕ
  | 7 => 480
  | 6 => 260
  | 5 => 44
  | 4 | 3 => 11
  | _ => 4

def main : IO Unit := do
  let C : Config := ⟨⟨1,1+3/10^10⟩,5⟩
  let n := C.order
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
  let some lo := Jet.gravity C (Jet.rat 1-g) | throw <| IO.userError "low"
  let some hi := Jet.gravity C (Jet.rat 1+g) | throw <| IO.userError "high"
  let C : Config := ⟨C.speed,C.order+2⟩
  let h := Exterior.bundle C lo hi
  emit "F" h.F
  emit "G" h.G
  let v := Rates.init C h
  emit "torque" v.force
  let P := Propose.make C v
  emit "poly" (Jet.pure P)
  emit "compress" (Jet.pure (compress P))
  for (key,j) in [("turn",Axis.turn),("work",.work),("left",.left),("right",.right),
      ("barLeft",.barLeft),("barRight",.barRight),("range",.range),("pace",.pace)] do
    emit key (v.component j)
  let mut count := 0
  let mut total := v.force.error
  for band in P.data do
    let mut ts := band.row.data
    let w := width band.order
    for _ in [:ts.length] do
      if ts.isEmpty then break
      let U := Series.term band.order ⟨ts.take w⟩
      let Q := ThreeBody.Space.Tidal.Shooting.Reduce.subtotal C v U
      total := total+Q.error
      emit s!"P{count}" (Jet.pure U)
      emit s!"D{count}" (Jet.pure (compress U))
      emit s!"L{count}" Q
      count := count+1
      ts := ts.drop w
  emit "cost" ⟨0,tailCost C total⟩
  IO.println "end"
