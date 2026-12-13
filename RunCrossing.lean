import ThreeBody.SpaceReadShort
import ThreeBody.SpaceArithCircuitProposal

open ThreeBody.Space ThreeBody.Space.Horizon ThreeBody.Space.Horizon.Shared
open ThreeBody.Space.Reading

/-! Reuse one table for the approach to contact and the departure. See docs/Crossing.md. -/
namespace CrossingCLI

def sendPoint (p : Point) : IO Unit := do
  let v := Arithmetic.output p.data
  let mut names := #[]
  for u in List.finRange 2 do
    for j in List.finRange 3 do
      for i in List.finRange 4 do
        names := names.push (toString (v (.inl (u,j,i))))
  for i in List.finRange 2 do names := names.push (toString (v (.inr i)))
  IO.println (String.intercalate " " names.toList)

def emit (p : Search.Positions) : IO Unit := do
  for body in [p.1,p.2.1,p.2.2] do IO.println s!"{body 0} {body 1} {body 2}"

def unit (a : Example) : ℚ :=
  (if a.index == 0 then 1 else if a.index == 1 then 40 else 4) / 10^27

def run (c : Arithmetic.Circuit.Plan) (a : Example) (h : Genuine a)
    (P : Plan) (j : ℕ) (back : Bool) (tol : ℚ) : IO Unit := do
  let start ← IO.monoMsNow
  let prep := preparation P j
  IO.eprintln s!"pair={a.index.val} back={back} j={j} terms={Shared.terms prep} + {Shared.terms P}"
  let J := crossing P c a h back j
  unless J.vectors == j * Shared.terms prep && J.trip.vectors == (P.steps+1) * Shared.terms P &&
      j ≤ J.runs && P.steps+1 ≤ J.trip.runs do throw <| IO.userError "ledger"
  let ops := J.runs*Arithmetic.Circuit.totalOps c (Shared.terms prep - 1) + J.trip.scalarOps P c
  IO.eprintln s!"vectors={J.vectors}+{J.trip.vectors} passes={J.runs}+{J.trip.runs} scalar={ops} built ms={(← IO.monoMsNow)-start}"
  IO.println s!"path {a.index.val} {back} {j} {P.steps} {P.nodes} {P.bits} {tol} {J.vectors} {J.trip.vectors} {J.runs} {J.trip.runs} {ops}"
  let C := J.trip.cache
  for i in [:P.steps+1] do
    let p := (C.page back i).1
    sendPoint p
  (← IO.getStdout).flush
  for m in [0,-1,1,-12,12,-34,34] do
    let T := (m:ℚ)*unit a
    let before ← IO.monoMsNow
    let some w := J.find P back T (tol/2) | throw <| IO.userError s!"no certificate for {T}"
    unless w.1.1 == back && tryTicket T (tol/2) w do throw <| IO.userError "wrong direction"
    let i := w.1.2.1.val
    let k := w.1.2.2.val
    let leftSign := chop (P.bits+8) (w.2.1.residual T)
    let rightSign := chop (P.bits+8) (w.2.2.residual T)
    IO.println s!"sample {T} {i} {k} {leftSign} {rightSign}"
    emit (shortOutput a tol w.2.1)
    (← IO.getStdout).flush
    IO.eprintln s!"T={T} table={i} k={k} ms={(← IO.monoMsNow)-before}"
  IO.eprintln s!"done pair={a.index.val} ms={(← IO.monoMsNow)-start}"

end CrossingCLI

def main (args : List String) : IO Unit := do
  let [which,dir,offset,exponent,bits,places] := args |
    throw <| IO.userError "usage: RunCrossing.lean (12|23|31|all) dir(+/-) retreat mesh-exponent bits places"
  let some j := offset.toNat? | throw <| IO.userError "offset"
  let some n := exponent.toNat? | throw <| IO.userError "exponent"
  let some b := bits.toNat? | throw <| IO.userError "precision"
  let some d := places.toNat? | throw <| IO.userError "tolerance"
  let some c := Arithmetic.Circuit.prepared? | throw <| IO.userError "circuit"
  unless 2 ≤ j && j ≤ 21 && Arithmetic.Circuit.ordinaryCost c do throw <| IO.userError "settings"
  unless ["12","23","31","all"].contains which && ["-","+"].contains dir do
    throw <| IO.userError "unknown pair or direction"
  let run := fun (a : Example) (h : Genuine a) =>
    CrossingCLI.run c a h ⟨2*j,2^n,b⟩ j (dir=="-") (2/10^d)
  if which == "12" || which == "all" then run pair₁ genuine₁
  if which == "23" || which == "all" then run pair₂ genuine₂
  if which == "31" || which == "all" then run pair₃ genuine₃
