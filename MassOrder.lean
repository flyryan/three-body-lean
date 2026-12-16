import ThreeBody.SpatialMassInputsExamples

/-! # Minimum order for a fixed list of three masses

Run `lake env lean --run MassOrder.lean 3 4 5 7000 41 59`.
For a pair of ratios run `lake env lean --run MassOrder.lean --ratios 70 1/31`.
Each line gives the exact inputs and the least order for one orbit.
The correctness theorems are Classify.order_ok and Prescribed.with_ratios.
This command runs the program in Lean's interpreter. The parser and the
execution of a particular command are outside the proof.
-/

open ThreeBody.Space.RootSigns
open ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Lift.Prescribed

private def rational? (s : String) : Option ℚ := do
  match s.splitOn "/" with
  | [n,d] =>
    let a ← n.toNat?
    let b ← d.toNat?
    guard (0<b)
    return (a:ℚ)/(b:ℚ)
  | [t] =>
    match t.splitOn "." with
    | [n] => return ((← n.toNat?):ℚ)
    | [n,f] =>
      let i ← n.toNat?
      let j ← f.toNat?
      return (i:ℚ)+(j:ℚ)/(10:ℚ)^f.length
    | _ => none
  | _ => none

private def number (s : String) : IO ℚ := do
  let some a := rational? s |
    throw <| IO.userError s!"expected an integer, fraction or decimal, received '{s}'"
  return a

private def positive (s : String) : IO ℚ := do
  let a ← number s
  if a≤0 then throw <| IO.userError "masses must be positive"
  return a

private def triples : List String → IO (List (ℚ × ℚ × ℚ))
  | [] => pure []
  | a::b::c::xs => do return (← positive a, ← positive b, ← positive c)::(← triples xs)
  | _ => throw <| IO.userError "expected complete triples"

private def parseRatios : List String → IO (List (ℚ × ℚ))
  | [] => pure []
  | a::b::xs => do
    let q ← positive a
    let z ← number b
    unless admissible q z do
      throw <| IO.userError "infeasible ratios (see docs/MassTest.md)"
    return (q,z)::(← parseRatios xs)
  | _ => throw <| IO.userError "expected pairs of ratios, e.g. 70 1/31"

def main (args : List String) : IO Unit := do
  if args == ["--help"] then
    IO.println "MassOrder.lean m1 m2 m3 [...]  or  MassOrder.lean --ratios q z [...]"
    IO.println "q = heaviest / sum of others. z = (difference of others / sum of others)^2."
    return
  if let "--ratios" :: xs := args then
    if xs.isEmpty then throw <| IO.userError "supply at least one ratio pair"
    for (q,z) in ← parseRatios xs do
      IO.println s!"{q} {z} {shapeOrder q z}"
      (← IO.getStdout).flush
    return
  if args.isEmpty then throw <| IO.userError "supply one or more mass triples, e.g. 7000 41 59"
  for (a,b,c) in ← triples args do
    IO.println s!"{a} {b} {c} {Classify.order a b c}"
    (← IO.getStdout).flush
