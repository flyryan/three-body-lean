import ThreeBody.SpaceFlyoutPreciseVerify

/-!
A line has four decimal integers, the numerator and positive denominator
of the central velocity, followed by those of its absolute uncertainty.
The return values cover every p in [1, 1 + 3/10^10]. Indices start at zero.
-/
open ThreeBody.Space.Tidal.Shooting.Precise.Lookup

def pair (q : ℚ) : String := s!"{q.num} {q.den}"

def fraction (num den : String) : Option ℚ := do
  let n ← num.toInt?
  let d ← den.toNat?
  guard (d ≠ 0)
  pure ((n:ℚ)/d)

def command (s : String) : String :=
  match s.trimAscii.toString.splitOn " " with
  | [a,b,c,d] =>
    match fraction a b, fraction c d with
    | some x, some δ =>
      match lookup x δ with
      | none => "outside"
      | some o =>
        let line n := s!"{n} {pair (dates n).1} {pair (dates n).2}"
        let hits := String.intercalate " " (o.passes.map line)
        s!"ok {pair o.lo} {pair o.hi} {o.passes.length} {hits}"
    | _,_ => "invalid"
  | _ => "invalid"

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let s ← input.getLine
    if s.isEmpty then break
    IO.println (command s)
