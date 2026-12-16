import ThreeBody.SpatialRoundingHistory

/-! # How accurately must we measure the ratio q?

The mass list is 100q, 41, 59. Assume q is rational and at least 0.59.
Run lake env lean --run MassPrecision.lean --help for usage.
The Lean proofs cover the functions in the imported module. The parser,
output formatting and execution of this command are outside the proof.
-/

open ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Cut.Farey
open ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading
open ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity.Reading.Grid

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
  let neg := s.startsWith "-"
  let some a := rational? (if neg then (s.drop 1).toString else s) |
    throw <| IO.userError s!"expected an integer, fraction or decimal, received '{s}'"
  return if neg then -a else a

private def capValue (s : String) : IO ℕ := do
  let some d := s.toNat? | throw <| IO.userError "expected a positive denominator cap"
  if d=0 then throw <| IO.userError "the cap must be at least 1"
  return d

private def reading (x r : String) : IO (ℚ × ℚ) := do
  let e ← number r
  if e<0 then throw <| IO.userError "the absolute error must be nonnegative"
  return (← number x,e)

private def usage : String :=
  "MassPrecision.lean --cap D [D ...]\n" ++
  "MassPrecision.lean --rounded D [D ...]\n" ++
  "MassPrecision.lean --grid D n\n" ++
  "MassPrecision.lean --bounded D p e\n" ++
  "MassPrecision.lean --interval p e\n" ++
  "For masses 100q, 41, 59 with rational q >= 0.59. D bounds the reduced denominator of q.\n" ++
  "n counts binary places after the point. Round q directly, nearest with halves up.\n" ++
  "p is the reported ratio, e the absolute error. Use integers, fractions or decimals."

def main (args : List String) : IO Unit := do
  match args with
  | ["--help"] => IO.println usage
  | "--cap" :: a :: xs =>
    for d in a :: xs do
      let D ← capValue d
      let b := (solve D).1
      IO.println s!"D={D}  q16={b.left}  q18={b.right}  bits={b.bits}"
  | "--rounded" :: a :: xs =>
    for d in a :: xs do
      let D ← capValue d
      let b := (solve D).1
      let (i,j) := profile b
      IO.println s!"D={D}  n={i} or n>={j}  relative error < 1/{factor b}"
  | ["--grid",d,t] =>
    let D ← capValue d
    let some n := t.toNat? | throw <| IO.userError "expected a nonnegative place count"
    let b := (solve D).1
    let l := nearest (2^n) b.left
    let r := nearest (2^n) b.right
    if l < r then
      IO.println s!"For a valid code z, use 16 if z <= {l}, else 18"
    else
      IO.println s!"Code {l} fits both q16={b.left} and q18={b.right}"
  | ["--bounded",d,x,r] =>
    let D ← capValue d
    let (p,e) ← reading x r
    match witness D p e 16, witness D p e 18 with
    | none, none => IO.println "No admissible ratio"
    | some l, none => IO.println s!"Order 16 only  q={l}"
    | none, some u => IO.println s!"Order 18 only  q={u}"
    | some l, some u => IO.println s!"Both orders  q16={l}  q18={u}"
  | ["--interval",x,r] =>
    let (p,e) ← reading x r
    if p+e<59/100 then
      IO.println "No admissible ratio"
    else
      match decideInterval p e with
      | some n => IO.println s!"Order {n} only"
      | none => IO.println "Both orders"
  | _ => throw <| IO.userError usage
