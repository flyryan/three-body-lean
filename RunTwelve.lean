import ThreeBody.SpaceNewtonTwelve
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

def readAll (file : String) : IO (List Panel) := do
  let a ← IO.FS.Handle.mk file .read
  let mut gs := []
  repeat
    let header ← a.getLine
    if header.isEmpty then break
    gs := (←readPanel a header)::gs
  return gs.reverse

def report (gs : List Panel) (b : Box) : IO Unit := do
  let mut count := 0
  let mut d := (10:ℚ)
  let mut q := (0:ℚ)
  let mut v := (0:ℚ)
  for g in gs do
    d := min d g.gap
    q := max q g.dq
    v := max v g.dv
    count := count + g.pos.1.1.length
  IO.println s!"end {gs.length} {b.time} {b.eq} {b.ev} {count}"
  IO.println s!"global {d} {q} {v}"
  emit b.q
  emit b.v

/-- Exercise the same step check on the first two sections and on
localized changes. This command makes no claim about the rest of the run. -/
def challenge (path : String) : IO Unit := do
  let a ← IO.FS.Handle.mk path .read
  let g ← readPanel a (← a.getLine)
  let h ← readPanel a (← a.getLine)
  let d := Enclosures.TestFlight.problem 1
  let L := laws d
  let b := origin d
  let step := Newton.check L b
  unless step g && Newton.check L (g.after b) h do
    throw <| IO.userError "first two sections must be valid"
  let xs := g.pos.1.1
  let ys := g.poles.1
  let bump := fun z => (z : ℤ) + (g.scale:ℤ)
  let edits : List (String × Panel) := [
    ("wrong start", {g with pos := ((xs.modify 0 bump,g.pos.1.2),g.pos.2)}),
    ("wrong velocity", {g with pos := ((xs.modify 1 bump,g.pos.1.2),g.pos.2)}),
    ("wrong curvature", {g with pos := ((xs.modify 2 bump,g.pos.1.2),g.pos.2)}),
    ("wrong force", {g with poles := (ys.modify 0 bump,g.poles.2)}),
    ("negative inverse cube", {g with poles := (ys.map Neg.neg,g.poles.2)}),
    ("excessive clearance", {g with gap := 4}),
    ("zero position error", {g with dq := 0}),
    ("zero speed error", {g with dv := 0}),
    ("wrong length", {g with span := g.span * 2}),
    ("missing first section", h)]
  for (name,u) in edits do
    if step u then throw <| IO.userError s!"accepted alteration {name}"
    IO.println s!"rejected {name}"
  IO.println s!"passed two sections and rejected {edits.length} changes"

end NewtonFile

/-- Run the exact acceptance function of Newton.twelve_ok. -/
def main (args : List String) : IO Unit := do
  if let ["challenge",path] := args then return ← NewtonFile.challenge path
  let [path] := args | throw <| IO.userError "usage: RunTwelve.lean [challenge] witness.wtn"
  let start ← IO.monoMsNow
  let gs ← NewtonFile.readAll path
  IO.eprintln s!"read {gs.length} sections, ms={(←IO.monoMsNow)-start}"
  let some b := twelve gs | throw <| IO.userError "failed physical-time certificate"
  IO.eprintln s!"accepted {gs.length} sections, ms={(←IO.monoMsNow)-start}"
  NewtonFile.report gs b
