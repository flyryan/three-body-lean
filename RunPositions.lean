import ThreeBody.SpatialLimited

/-! Position queries with rational physical input. See docs/Cartesian.md. -/

open ThreeBody.Space ThreeBody.Space.Enclosures

namespace CartesianCLI

def parse (word : String) : IO ℚ := do
  match word.splitOn "/" with
  | [s] =>
    let some n := s.toInt? | throw <| IO.userError s!"invalid integer {s}"
    return (n:ℚ)
  | [s,t] =>
    let some n := s.toInt? | throw <| IO.userError s!"invalid numerator {s}"
    let some k := t.toNat? | throw <| IO.userError s!"invalid denominator {t}"
    if k == 0 then throw <| IO.userError "zero denominator"
    return (n:ℚ) / (k:ℚ)
  | _ => throw <| IO.userError s!"invalid fraction {word}"

def triple (q : Array ℚ) (j : ℕ) : Search.Point := ![q[j]!,q[j+1]!,q[j+2]!]

def bodies (q : Array ℚ) (j : ℕ) : Search.Positions :=
  (triple q j,triple q (j+3),triple q (j+6))

def report (line : String) (index : ℕ) (auto : Bool) (limit : ℕ) : IO Unit := do
  let fields := (line.replace "\t" " " |>.splitOn " ").filter (!·.isEmpty)
  unless fields.length == 24 do
    throw <| IO.userError s!"query {index} needs 24 numbers, got {fields.length}"
  let q := (← fields.mapM parse).toArray
  let d : Problem := ⟨q[0]!,q[1]!,q[2]!,q[3]!,bodies q 4,bodies q 13⟩
  let t := q[22]!
  let ε := q[23]!
  if h : d.Valid then
    unless 0 < ε do throw <| IO.userError "position tolerance must be positive"
    let response := if auto then d.run t ε limit else d.limited t ε limit
    let some r := response | IO.println s!"limit {index} {limit}"; return
    let p := r.certificate
    unless (p.verify (ε/2)).isSome do throw <| IO.userError "packet failed recheck"
    IO.println s!"query {index} time {t} tolerance {ε} spin {d.spin h} terms {p.box.N} bits {p.box.k}"
    for v in [r.xyz.1,r.xyz.2.1,r.xyz.2.2] do
      IO.println s!"{v 0} {v 1} {v 2}"
  else throw <| IO.userError "positive masses and gravity and three distinct positions required"

end CartesianCLI

def main (args : List String) : IO Unit := do
  let (file,auto,limit) ← match args with
  | [file] => pure (file,false,3)
  | [file,"auto"] => pure (file,true,3)
  | [file,n] => do
    let some limit := n.toNat? | throw <| IO.userError "expected auto or a level limit"
    pure (file,false,limit)
  | _ => throw <| IO.userError "usage: RunPositions.lean input.txt [auto | maximum-level]"
  let contents ← IO.FS.readFile file
  let mut index := 0
  for raw in contents.splitOn "\n" do
    let s := raw.trimAscii.toString
    unless s.isEmpty || s.startsWith "#" do
      index := index+1
      CartesianCLI.report s index auto limit
  if index == 0 then throw <| IO.userError "empty query file"
