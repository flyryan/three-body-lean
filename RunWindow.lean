import ThreeBody.SpatialWindowShort
import ThreeBody.SpaceArithCircuitProposal

/-! Multiple physical times for each rational initial condition. See docs/Reuse.md. -/

open ThreeBody.Space ThreeBody.Space.Enclosures
open ThreeBody.Space.Horizon ThreeBody.Space.Horizon.Shared

namespace WindowCLI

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

def group (c : Arithmetic.Circuit.Plan) (P : Plan) (line : String) (i : ℕ) : IO Unit := do
  let fields := (line.replace "\t" " " |>.splitOn " ").filter (!·.isEmpty)
  if fields.length < 24 then
    throw <| IO.userError s!"group {i} needs 22 initial values, a tolerance and at least one time"
  let q := (← fields.mapM parse).toArray
  let d : Problem := ⟨q[0]!,q[1]!,q[2]!,q[3]!,bodies q 4,bodies q 13⟩
  let ε := q[22]!
  unless 0 < ε do throw <| IO.userError "position tolerance must be positive"
  let some S := buildStore P c d |
    throw <| IO.userError "positive masses and gravity and three distinct positions required"
  unless S.vectors == uniqueCost P && 2*P.steps+1 ≤ S.runs &&
      S.cache.forward.size == P.steps+1 && S.cache.reverse.size == P.steps+1 do
    throw <| IO.userError "inconsistent table counts"
  IO.println s!"group {i} steps {P.steps} nodes {P.nodes} bits {P.bits} terms {Shared.terms P}"
  IO.println s!"vectors {S.vectors} passes {S.runs} ops {S.scalarOps P c} tests {comparisons P}"
  for t in q.extract 23 q.size do
    let some (v,y) := readShort P S d t ε |
      IO.println s!"inconclusive {t}"
      continue
    IO.println s!"time {t} tolerance {ε} backward {v.1} step {v.2.1.val} node {v.2.2.val} places {outputBits ε}"
    for body in [y.1,y.2.1,y.2.2] do IO.println s!"{body 0} {body 1} {body 2}"

end WindowCLI

def main (args : List String) : IO Unit := do
  let [file,steps,mesh,bits] := args |
    throw <| IO.userError "usage: RunWindow.lean input.txt steps mesh-exponent bits"
  let some m := steps.toNat? | throw <| IO.userError "invalid step count"
  let some n := mesh.toNat? | throw <| IO.userError "invalid mesh exponent"
  let some b := bits.toNat? | throw <| IO.userError "invalid precision"
  let some c := Arithmetic.Circuit.prepared? | throw <| IO.userError "invalid instructions"
  unless Arithmetic.Circuit.ordinaryCost c do throw <| IO.userError "unexpected circuit counts"
  let mut i := 0
  for raw in (← IO.FS.readFile file).splitOn "\n" do
    let line := raw.trimAscii.toString
    unless line.isEmpty || line.startsWith "#" do
      i := i + 1
      WindowCLI.group c ⟨m,2^n,b⟩ line i
  if i == 0 then throw <| IO.userError "empty input"
