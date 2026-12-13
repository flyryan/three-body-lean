import ThreeBody.TurnExamples

/-!
Run with "lake env lean --run RunLaunch.lean". The text reader and the
labels below are a user interface. The verified functions are assess,
count and countAt. All rational examples have a separate kernel check.
-/

open ThreeBody.Exact

def signName : Ordering → String
  | .lt => "negative"
  | .eq => "zero"
  | .gt => "positive"

def verdictName : Verdict → String
  | .outsideDomain => "outside domain (the points do not form a triangle)"
  | .direct => "direct collapse"
  | .noCollision .spin => "triple collision excluded (angular momentum)"
  | .noCollision .outward => "triple collision excluded (no initial contraction)"
  | .noCollision .inwardSpeed => "triple collision excluded (inward speed)"
  | .noCollision .equilateral => "triple collision excluded (equilateral test)"
  | .noDirect .nonradial => "direct collapse excluded (nonradial velocity)"
  | .noDirect .shapeDirection => "direct collapse excluded (shape direction)"
  | .noDirect .shapeSpeed => "direct collapse excluded (shape improves too slowly)"
  | .noDirect .pairTurn => "direct collapse excluded (turning direction)"
  | .undecided => "undecided"

def countName : Count → String
  | .outsideDomain => "outside domain"
  | .zero => "none"
  | .one => "exactly one"
  | .two => "exactly two"
  | .atLeastTwo => "at least two"
  | .undecided => "undecided"

def report {n : ℕ} (p : Parameters) (Q V : Triple n) : IO Unit := do
  IO.println s!"Given velocities    {verdictName (p.assess Q V)}"
  if regular Q then
    IO.println s!"Centered energy     {signName (p.energy Q V)}"
    IO.println s!"Direct launches     {countName (p.count Q V)} at this energy"

open ThreeBody.Exact.Examples in
def demo : IO Unit := do
  IO.println "Masses 17, 26, 41. All sides shorten."
  report uneven triangle17 (closing (1/2))
  IO.println "\nDouble each velocity."
  report uneven triangle17 (closing 1)
  IO.println "\nDouble each velocity again. Check which way the sides turn."
  report uneven triangle17 (closing 2)
  IO.println "\nTwo launches on the same 3-4-5 triangle with unit masses."
  report unitMass legs wrong
  report unitMass legs survives
  IO.println "\nKeep the triangle and choose an energy."
  for e in [(-27/4:ℚ),-20/3,-19/3,-35/8,0] do
    IO.println s!"  {e}   {countName (uneven.countAt triangle17 e)}"
  IO.println "\nEquilateral triangle in 3D. Initially expanding."
  report asymmetric equal3 (scaling3 2)
  IO.println "\n3-4-5 triangle. Exact inward-speed threshold."
  report boundary right approach
  IO.println "\nSign of the threshold expression for three values of gravity"
  for p in [minus,boundary,plus] do
    IO.println s!"  {p.g}   {signName (residual p)}"

def readRat (word : String) : Option ℚ := do
  match word.splitOn "/" with
  | [x] => return (← x.toInt? : ℤ)
  | [x,y] =>
    let d ← y.toNat?
    if d = 0 then none else return (← x.toInt? : ℤ) / (d : ℚ)
  | _ => none

def readVec (n : ℕ) (values : List ℚ) (offset : ℕ) : Vec n :=
  fun i => values[offset+i.val]?.getD 0

def readTriple (n : ℕ) (values : List ℚ) (offset : ℕ) : Triple n :=
  (readVec n values offset,readVec n values (offset+n),readVec n values (offset+2*n))

def usage : String := String.intercalate "\n" [
  "lake env lean --run RunLaunch.lean",
  "  test N m1 m2 m3 G q1 q2 q3 v1 v2 v3",
  "  count N m1 m2 m3 G q1 q2 q3 energy",
  "Use N coordinates for each q or v. Use integers or fractions like -3/7.",
  "With no arguments, run the examples."
]

def reject (message : String) : IO UInt32 := do
  IO.eprintln message
  IO.eprintln usage
  return 2

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    demo
    return 0
  if args = ["--help"] then
    IO.println usage
    return 0
  let op :: dim :: inputs := args | return ← reject "Missing arguments."
  let some n := dim.toNat? | return ← reject "N must be an integer."
  if n < 2 then return ← reject "N must be at least 2."
  let some (a :: b :: c :: g :: values) := inputs.mapM readRat
    | return ← reject "Expected rational masses, gravity and coordinates."
  if hp : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < g then
    let p : Parameters := ⟨a,b,c,g,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2⟩
    let Q := readTriple n values 0
    if op = "test" && values.length == 6*n then
      report p Q (readTriple n values (3*n))
      return 0
    if op = "count" && values.length == 3*n+1 then
      let some e := values[3*n]? | return ← reject "Missing target energy."
      IO.println s!"Direct launches     {countName (p.countAt Q e)} at energy {e}"
      return 0
    return ← reject "Check the operation and number of coordinates."
  else return ← reject "Masses and gravity must be positive."
