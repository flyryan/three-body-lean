import ThreeBody.SpaceNewtonBurrauTest
open ThreeBody.Space ThreeBody.Space.Newton

namespace NewtonFile

def number (s : String) : IO ℚ := do
  match s.splitOn "/" with
  | [m,n] =>
    let some a := m.toInt? | throw <| IO.userError "bad signed integer"
    let some b := n.toNat? | throw <| IO.userError "bad denominator"
    if b == 0 then throw <| IO.userError "zero denominator"
    return (a:ℚ)/(b:ℚ)
  | [m] =>
    let some a := m.toInt? | throw <| IO.userError "bad integer"
    return a
  | _ => throw <| IO.userError "malformed fraction"

def emit (p : Search.Positions) : IO Unit := do
  for body in [p.1,p.2.1,p.2.2] do IO.println s!"{body 0} {body 1} {body 2}"


def readLine (a : IO.FS.Handle) : IO (List String) := do
  let s ← a.getLine
  if s.isEmpty then throw <| IO.userError "missing polynomial"
  let r := s.trimAscii.toString
  if r.isEmpty then return []
  return r.splitOn " "

def readVZ (a : IO.FS.Handle) : IO Vec := do
  let one := fun _ : Unit => do
    let some z := (← readLine a).mapM String.toInt? | throw <| IO.userError "integer coefficients"
    pure z
  return (←one (),←one (),←one ())

def readPanel (a : IO.FS.Handle) (line : String) : IO Panel := do
  let [k,h,d,r,s] := line.trimAscii.toString.splitOn " " | throw <| IO.userError "header"
  let some n := k.toNat? | throw <| IO.userError "binary places"
  let R : ℕ := 2^n
  let p ← readVZ a
  let q ← readVZ a
  let v ← readVZ a
  let w ← readVZ a
  return ⟨R,←number h,(←number d)/R,(←number r)/R,(←number s)/R,(p,q,v),w⟩

end NewtonFile

/-- Evaluate Burrau.test by streaming the list from disk. Every panel is
checked, the initial and terminal conditions are fixed in the imported module. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "one polynomial file"
  let start ← IO.monoMsNow
  let f ← IO.FS.Handle.mk path .read
  let mut b := Burrau.launch
  let mut n := 0
  let mut rows := 0
  let mut worstQ : ℚ := 0
  let mut worstV : ℚ := 0
  let mut minimum : ℚ := 0
  repeat
    let head ← f.getLine
    if head.isEmpty then break
    let g ← NewtonFile.readPanel f head
    let some out := Burrau.step Burrau.model (7*Burrau.noise) (1/2500) b g
      | throw <| IO.userError s!"rejected panel {n+1} at {b.time}"
    b := out
    worstQ := max worstQ g.dq
    worstV := max worstV g.dv
    minimum := if n == 0 then g.gap else min minimum g.gap
    rows := rows + g.pos.1.1.length
    n := n+1
    if n == 1 || n % 50 == 0 || b.time == 72 then
      IO.eprintln s!"checked {n} at {b.time}, ms={(←IO.monoMsNow)-start}"
  unless Burrau.fits b Burrau.terminal do throw <| IO.userError "terminal box mismatch"
  IO.println s!"accepted {n} steps to {b.time}, {rows} rows"
  IO.println s!"global {minimum} {worstQ} {worstV}"
  IO.println s!"final {b.eq} {b.ev}"
  NewtonFile.emit b.q
  NewtonFile.emit b.v
