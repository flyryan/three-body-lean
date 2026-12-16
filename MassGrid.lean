import ThreeBody.SpatialSplitSearchLimit

/-! # Splits requiring order eighteen near the first transition

Run `lake env lean --run MassGrid.lean 11701288 1000000` from the project root.
Give the heavy mass first, in the same units as the integer lighter total.
The proofs cover the rational inputs to solve. Parsing, printing and the
execution of the command are outside the proof.
-/

open ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.SplitSearch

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

private def display (a : ℚ) (n : ℕ) : IO Unit := do
  if n < 2 || n > 10^60 then
    throw <| IO.userError "the lighter total must be an integer between 2 and 10^60"
  if a < n || a*94006 > 1100000*(n:ℚ) then
    throw <| IO.userError "the heavy mass divided by the lighter total must lie in [1,1100000/94006]"
  let out := solve a n
  let lo := if out.count == 0 then "-" else toString out.first
  let hi := if out.count == 0 then "-" else toString (out.first+out.count-1)
  IO.println s!"{a} {n} {lo} {hi} {out.count} {out.trace.length} {limit n}"
  (← IO.getStdout).flush

private def pairs : List String → IO Unit
  | [] => pure ()
  | a::n::xs => do
    let some heavy := rational? a | throw <| IO.userError "expected a nonnegative rational heavy mass"
    let some total := n.toNat? | throw <| IO.userError "expected an integer lighter total"
    display heavy total
    pairs xs
  | _ => throw <| IO.userError "expected pairs of heavy mass and lighter total"

def main (args : List String) : IO Unit := do
  if args == ["--help"] then
    IO.println "MassGrid.lean heavy lighter_total [heavy lighter_total ...]"
    IO.println "Outputs heavy, lighter total, first and last smaller masses needing 18, count, queries, limit."
    return
  if args.isEmpty then throw <| IO.userError "example arguments: 11701288 1000000"
  IO.println "heavy total first last count queries limit"
  pairs args
