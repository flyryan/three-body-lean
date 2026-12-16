import ThreeBody.SpaceFlyoutCoulombImpactProgPhysical

/-! Evaluate the contact series over ℚ, one whitespace-separated row per line.
The first integer of each line is the last requested order, followed by
eleven numerator-denominator pairs in the field order of Program.Input. -/
open ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Program

def rationals : List String → Option (List ℚ)
  | [] => some []
  | x::y::xs => do
    let a ← x.toInt?
    let b ← y.toNat?
    if b == 0 then none else
      return ((a : ℚ)/b)::(← rationals xs)
  | _ => none

def readTask (s : String) : Option (ℕ × Input ℚ) := do
  let n::xs := (s.splitOn " ").filter (· != "") | none
  let k ← n.toNat?
  let [i,l,z,p,y,v,a,g,h,w,r] ← rationals xs | none
  return (k,⟨i,l,z,p,y,v,a,g,h,w,r⟩)

def row (u : Input ℚ) (n : ℕ) : String :=
  let f := batch u n
  String.intercalate " " ((List.range (n+1)).map fun i =>
    let x := f i
    s!"{x.num}/{x.den}")

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let s ← input.getLine
    if s.isEmpty then break
    let some (n,u) := readTask s.trimAscii.toString
      | throw (IO.userError "Expected order and 11 rational numerators/positive denominators")
    IO.println (row u n)
