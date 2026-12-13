import ThreeBody.SpatialCertifiedTime
import ThreeBody.SpatialRadialVerdict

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

inductive Mode where
  | bounded (limit : ℕ)
  | auto
  | screen
  | radial
  | certified

def report (line : String) (index : ℕ) (mode : Mode) : IO Unit := do
  let fields := (line.replace "\t" " " |>.splitOn " ").filter (!·.isEmpty)
  let needed := match mode with
    | .radial => 22
    | _ => 24
  unless fields.length == needed do
    throw <| IO.userError s!"query {index} needs {needed} numbers, got {fields.length}"
  let q := (← fields.mapM parse).toArray
  let d : Problem := ⟨q[0]!,q[1]!,q[2]!,q[3]!,bodies q 4,bodies q 13⟩
  if h : d.Valid then
    if let .radial := mode then
      let p := d.parameters h
      let status := match d.boundTest h with
        | none => "nonnegative"
        | some true => "collapse"
        | some false => "continues"
      IO.println s!"query {index} velocity {p.radial d.X d.V} central {p.central d.X} endpoint {status}"
      return
    let t := q[22]!
    let ε := q[23]!
    unless 0 < ε do throw <| IO.userError "position tolerance must be positive"
    if let .screen := mode then
      IO.println s!"query {index} time {t} spin {d.spin h} quadratic {d.protectedTime h t} guaranteed {d.guaranteed h t}"
      return
    let response := match mode with
      | .auto => d.run t ε 3
      | .bounded n => d.limited t ε n
      | .certified => d.certified h t ε
      | .screen | .radial => none
    let some r := response |
      match mode with
      | .certified => IO.println s!"inconclusive {index}"
      | .bounded n => IO.println s!"limit {index} {n}"
      | _ => IO.println s!"limit {index} 3"
      return
    let p := r.certificate
    unless (p.verify (ε/2)).isSome do throw <| IO.userError "packet failed recheck"
    IO.println s!"query {index} time {t} tolerance {ε} spin {d.spin h} terms {p.box.N} bits {p.box.k}"
    for v in [r.xyz.1,r.xyz.2.1,r.xyz.2.2] do
      IO.println s!"{v 0} {v 1} {v 2}"
  else throw <| IO.userError "positive masses and gravity and three distinct positions required"

end CartesianCLI

def main (args : List String) : IO Unit := do
  let (file,mode) ← (match args with
  | [file] => pure (file,.bounded 3)
  | [file,"auto"] => pure (file,.auto)
  | [file,"screen"] => pure (file,.screen)
  | [file,"radial"] => pure (file,.radial)
  | [file,"certified"] => pure (file,.certified)
  | [file,n] => do
    let some limit := n.toNat? | throw <| IO.userError "expected auto, screen, radial, certified or a level limit"
    pure (file,.bounded limit)
  | _ => throw <| IO.userError "usage: RunPositions.lean input.txt [auto | screen | radial | certified | maximum-level]" : IO (String × CartesianCLI.Mode))
  let contents ← IO.FS.readFile file
  let mut index := 0
  for raw in contents.splitOn "\n" do
    let s := raw.trimAscii.toString
    unless s.isEmpty || s.startsWith "#" do
      index := index+1
      CartesianCLI.report s index mode
  if index == 0 then throw <| IO.userError "empty query file"
