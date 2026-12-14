import ThreeBody.SpatialRibbonMixed

open ThreeBody.Space.Newton.Ribbon.SevenRun

open ThreeBody.Space.Newton.Ribbon.Recover

/-! Predict the seven times and distances or estimate the launch multiplier.
The physical model and sensor tolerances are supplied assumptions.
RunRibbon.lean performs the separate trajectory check. -/
private def bad {α} (msg : String) : IO α := throw <| IO.userError msg

private def number (s : String) : IO ℚ := do
  if s.length > 1024 then return ← bad "number too long"
  match s.splitOn "/" with
  | [a,b] =>
    let some n := a.toInt? | return ← bad "invalid numerator"
    let some d := b.toNat? | return ← bad "invalid denominator"
    if d == 0 then return ← bad "zero denominator"
    return (n:ℚ)/d
  | [_] =>
    match s.splitOn "." with
    | [a] =>
      let some n := a.toInt? | return ← bad "expected integer, fraction or decimal"
      return (n:ℚ)
    | [a,b] =>
      let some n := a.toInt? | return ← bad "expected integer before decimal point"
      let some d := b.toNat? | return ← bad "expected decimal digits"
      let tail : ℚ := d / (10:ℚ)^b.length
      return if a.startsWith "-" then (n:ℚ) - tail else (n:ℚ) + tail
    | _ => return ← bad "invalid decimal"
  | _ => return ← bad "invalid fraction"

private def tolerance (s : String) : IO ℚ := do
  let ε ← number s
  if ε < 0 then return ← bad "error must be nonnegative"
  return ε

private def idx (s : String) : IO Index := do
  let some i := s.toNat? | return ← bad "expected a slot in 0..13"
  if h : i < 14 then return ⟨i,h⟩
  return ← bad "slot outside 0..13"

private def result (v ε : ℚ) : IO Unit := do
  let r := 7/(10:ℚ)^19 + 75012000 * ε
  IO.println s!"multiplier {v} {r} {max (-2) (v-r)} {min 2 (v+r)}"

def main (args : List String) : IO Unit := do
  match args with
  | ["forward",m,d] =>
    let a ← number m
    let δ ← tolerance d
    unless |a| ≤ 2 do return ← bad "multiplier outside [-2,2]"
    let mut bill : ℕ := 0
    for i in List.finRange 14 do
      let p := predict a δ i
      bill := bill+p.stages
      let name := if i.val%2 == 0 then "time" else "distance"
      let pair := if (row i).val%2 == 0 then 23 else 13
      IO.println s!"{i.val} {(row i).val+1} {pair} {name} {p.center} {p.radius} {p.center-p.radius} {p.center+p.radius}"
    if bill != 168 then return ← bad "unexpected number of stages"
  | ["two",noise,a,u,b,v] =>
    let ε ← tolerance noise
    let i ← idx a
    let j ← idx b
    if i == j then return ← bad "give two different slots"
    let x ← number u
    let y ← number v
    result (two (fun k => if k == i then x else y) i j) ε
  | mode :: noise :: values =>
    unless mode == "robust" || mode == "mixed" do return ← bad "unknown estimation mode"
    let ε ← tolerance noise
    unless values.length == 14 do return ← bad "expected 14 readings in chronological time, distance order"
    let mut a : Array ℚ := #[]
    let mut erasures := 0
    for s in values do
      if s == "?" then
        erasures := erasures+1
        a := a.push 0
      else
        a := a.push (← number s)
    if mode == "robust" && erasures > 6 then return ← bad "more than six erasures"
    if erasures > 12 then return ← bad "at least two retained readings required"
    if ha : a.size = 14 then
      let f : Index → ℚ := fun i => a[i.val]'(ha.symm ▸ i.isLt)
      if mode == "mixed" then
        let labels := Finset.univ.filter fun i : Index => values[i.val]? != some "?"
        unless labels.card + erasures == 14 do return ← bad "internal label count"
        result (mixed labels f) ε
      else
        result (decode f) ε
    else
      return ← bad "internal input length"
  | _ =>
    return ← bad "forward lambda maxError | two maxError slotI measurementI slotJ measurementJ | robust or mixed maxError 14-readings"
