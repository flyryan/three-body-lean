import ThreeBody.SpaceReadOffset
import ThreeBody.SpaceArithCircuitProposal

/-! Build ordinary Cartesian starts for six known impacts. See docs/Impact.md. -/

open ThreeBody.Space ThreeBody.Space.Enclosures ThreeBody.Space.Reading

namespace ImpactCLI

def emit (v : Trio) (k : ℕ) : IO Unit := do
  for p in [v.1,v.2.1,v.2.2] do
    let a := [p.x,p.y,p.z].map (fun z => toString (approx z.data z.readable k))
    IO.println (String.intercalate " " a)

def run (c : Arithmetic.Circuit.Plan) (a : Example) (h : Genuine a) (q : ℚ) (hq : Offset q)
    (digits levels : ℕ) (ε : ℚ) : IO Unit := do
  let row := initial a h c q hq
  let k := 32 * ((digits+31)/32)
  let t := approx row.time.data row.time.readable k
  IO.println s!"data {a.index.val} {q} {k} {t}"
  emit row.x k
  emit row.v k
  if levels == 0 then
    IO.println "data-only"
    return
  let p := limit a.sys row (initial_global c h hq) ε (levels-1)
  let some y := p | IO.println "limit"; return
  let r := y.certificate
  unless (r.verify (ε/2)).isSome do throw <| IO.userError "invalid packet"
  IO.println s!"hit {ε} {r.box.N} {r.box.k} {r.box.l} {r.box.r}"
  for u in [y.xyz.1,y.xyz.2.1,y.xyz.2.2] do
    IO.println s!"{u 0} {u 1} {u 2}"

end ImpactCLI

def main (args : List String) : IO Unit := do
  let [which,whereAt,prec,maxLevels,places] := args | throw <| IO.userError "usage: RunImpact.lean (12|23|31|all) (-|+|both) bits levels places"
  let some k := prec.toNat? | throw <| IO.userError "bits"
  let some m := maxLevels.toNat? | throw <| IO.userError "levels"
  let some d := places.toNat? | throw <| IO.userError "places"
  let some c := Arithmetic.Circuit.prepared? | throw <| IO.userError "circuit"
  let run := fun (a : Example) (h : Genuine a) => do
    if whereAt == "-" || whereAt == "both" then
      ImpactCLI.run c a h (-(1/257)) (by constructor <;> norm_num) k m (1/10^d)
    if whereAt == "+" || whereAt == "both" then
      ImpactCLI.run c a h (1/257) (by constructor <;> norm_num) k m (1/10^d)
  unless ["12","23","31","all"].contains which && ["-","+","both"].contains whereAt do
    throw <| IO.userError "case or side"
  if which == "12" || which == "all" then run pair₁ genuine₁
  if which == "23" || which == "all" then run pair₂ genuine₂
  if which == "31" || which == "all" then run pair₃ genuine₃
