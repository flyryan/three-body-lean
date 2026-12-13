import ThreeBody.SpatialTransportWide
import ThreeBody.SpatialTransportSharp
import ThreeBody.SpatialTransportDistant
import ThreeBody.SpatialResponseCase
import ThreeBody.SpatialFamilyCases
import ThreeBody.SpatialTimingSeven
import ThreeBody.SpatialTimingInputs
import ThreeBody.SpatialLongScan
import ThreeBody.SpatialTwentySeven
import ThreeBody.SpatialNominalResult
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

def readColumn (f : IO.FS.Handle) : IO Transport.Column := do
  let q ← readVZ f
  let r ← readVZ f
  let s ← readVZ f
  let w ← readVZ f
  return ⟨(q,r,s),w⟩

def readRow (f : IO.FS.Handle) : IO (Vector Transport.Column 3) := do
  return ⟨#[←readColumn f,←readColumn f,←readColumn f],rfl⟩

def readFrame (f : IO.FS.Handle) : IO (Transport.Table Transport.Column) := do
  return ⟨#[←readRow f,←readRow f,←readRow f,←readRow f,←readRow f,←readRow f,←readRow f],rfl⟩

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

/- Independent negative controls. Every test calls the exported checks.
They exercise the interpreter on deliberately altered inputs. -/
open ThreeBody.Space.Local
open Enclosures.TestFlight (problem)

def reject (label : String) (b : Bool) : IO Unit := do
  if b then throw <| IO.userError s!"accepted changed data for {label}"

def panelChanges (g k : Panel) : List (String × Panel) :=
  let large := (g.scale:ℤ)
  let q := g.pos
  let w := g.poles
  [
    ("zero span", {g with span := 0}),
    ("reversed time", {g with span := -g.span}),
    ("wrong units", {g with scale := g.scale * 2}),
    ("false floor", {g with gap := 4}),
    ("no position error", {g with dq := 0}),
    ("no velocity error", {g with dv := 0}),
    ("initial location", {g with pos := ((plus q.1.1 [large],q.1.2),q.2)}),
    ("initial velocity", {g with pos := ((plus q.1.1 [0,large],q.1.2),q.2)}),
    ("eighth power", {g with pos := ((plus q.1.1 [0,0,0,0,0,0,0,0,large/1024],q.1.2),q.2)}),
    ("pole", {g with poles := (plus w.1 [large/4096], w.2)}),
    ("second panel first", k)]

/-- Exercise the force and error estimates on two steps. The radius
is fixed by the mode and does not come from the polynomial file. -/
def testFamily (j : Family.Request) (path : String) : IO Unit := do
  let f ← IO.FS.Handle.mk path .read
  let g ← NewtonFile.readPanel f (← f.getLine)
  let k ← NewtonFile.readPanel f (← f.getLine)
  let L := Family.gravityLaw
  let δ := 7*j.radius
  let b := Family.seed j.radius
  let test := Tight.check L δ
  unless test b g && test (g.after b) k do
    throw <| IO.userError "first two steps must pass"
  let bad := panelChanges g k
  for (label,p) in bad do reject label (test b p)
  for P in [{L with a := L.a+1/1000}, {L with b := L.b-1/1000}, {L with c := L.c+1/1000}] do
    reject "changed gravitational product" (Tight.check P δ b g)
  reject "negative parameter margin" (Tight.check L (-δ) b g)
  reject "larger parameter margin" (Tight.check L (100*δ) b g)
  reject "larger initial position margin" (test {b with eq := 4*b.eq} g)
  reject "larger initial velocity margin" (test {b with ev := 4*b.ev} g)
  reject "larger input box" (Tight.check L (2*δ) (Family.seed (2*j.radius)) g)
  reject "duplicate first step" (test (g.after b) g)
  IO.println s!"accepted two steps and rejected {bad.length+9} changes"

def testFirst (g k : Panel) : IO Nat := do
  let b := origin (problem 1)
  let L := laws (problem 1)
  unless check L b g do throw <| IO.userError "reference failed first step"
  let bad := panelChanges g k
  for (label,p) in bad do reject label (check L b p)
  reject "changed gravitational parameter" (check {L with c := L.c+1/1000000} b g)
  reject "rounded away impulse" (check L (origin (problem 0)) g)
  reject "duplicate first panel" (check L (g.after b) g)
  reject "truncated trajectory" (sevenCheck [g]).isSome
  return bad.length+4

def testPass (b : Box) (g : Panel) (m : Report) : IO Nat := do
  unless single b g m do throw <| IO.userError s!"reference bracket {m.left}"
  let r := m.right-m.left
  let d := m.upper-m.lower
  let changed := if m.label = .bc then Pair.ac else Pair.bc
  let bad : List (String × Report) := [
    ("other pair",{m with label := changed}),
    ("swapped bounds",{m with left := m.right, right := m.left}),
    ("disjoint earlier",{m with left := m.left-2*r, right := m.left-r}),
    ("disjoint later",{m with left := m.right+r, right := m.right+2*r}),
    ("too small",{m with lower := m.lower-2*d, upper := m.lower-d}),
    ("too large",{m with lower := m.upper+d, upper := m.upper+2*d}),
    ("equality at threshold",{m with upper := 3/5})]
  for (label,x) in bad do reject label (single b g x)
  reject "forgotten visit" (count b [g] [])
  reject "invented extra visit" (count b [g] [m,m])
  reject "false separator" (gate ((m.left+m.right)/2) b.time [g])
  return bad.length+3

def controls (path : String) (reports : List Report) : IO Unit := do
  let gs ← NewtonFile.readAll path
  let g::k::_ := gs | throw <| IO.userError "two panels required"
  let n ← testFirst g k
  let mut b := origin (problem 1)
  let mut rest := reports
  let mut nc := 0
  for sector in gs do
    unless noVisit sector do
      let m::ms := rest | throw <| IO.userError "missing record"
      nc := nc + (← testPass b sector m)
      rest := ms
    b := sector.after b
  unless rest.isEmpty do throw <| IO.userError "leftover record"
  IO.println s!"rejected {n+nc} including {n} trajectory controls and {nc} event controls"
def emitCounts (ms : List Report) : IO Unit := do
  IO.println s!"counts {ms.length} {ms.length} threshold 3/5"
  for m in ms do
    let i := match m.label with
      | .ab => "12"
      | .bc => "23"
      | .ac => "13"
    IO.println s!"pass {i} {m.left} {m.right} {m.lower} {m.upper}"

/-- Read one panel, apply Scan.step and discard its polynomials.
The state used by the acceptance test is the one in Scan.accept.
The other accumulators provide statistics only. -/
def stream49 (path : String) : IO Unit := do
  let began ← IO.monoMsNow
  let plan := Extended.time49
  let p := problem 1
  let L := laws p
  let file ← IO.FS.Handle.mk path .read
  let mut s := Scan.start p plan.marks plan.cuts
  let mut n := 0
  let mut rows := 0
  let mut maxQ : ℚ := 0
  let mut maxV : ℚ := 0
  let mut gap : ℚ := 0
  repeat
    let line ← file.getLine
    if line.isEmpty then break
    let g ← NewtonFile.readPanel file line
    let some next := Scan.step L (1/2500) s g
      | throw <| IO.userError s!"rejected step {n+1} at {s.box.time}"
    s := next
    maxQ := max maxQ g.dq
    maxV := max maxV g.dv
    gap := if n = 0 then g.gap else min gap g.gap
    rows := rows + g.pos.1.1.length
    n := n + 1
    if n = 1 || n % 50 == 0 then
      IO.eprintln s!"checked {n} at {s.box.time}, remaining {s.pending.length}, ms={(←IO.monoMsNow)-began}"
  let some b := Scan.finish p plan.finish (1/2500) (1/10^50) (1/10^50) plan.marks plan.cuts s
    | throw <| IO.userError "missing visits, separation tests or final requirements"
  IO.eprintln s!"accepted {n} sections, ms={(←IO.monoMsNow)-began}"
  IO.println s!"end {n} {b.time} {b.eq} {b.ev} {rows}"
  IO.println s!"global {gap} {maxQ} {maxV}"
  NewtonFile.emit b.q
  NewtonFile.emit b.v
  emitCounts plan.marks

/-- Read one panel, check motion, minima and threshold crossings.
The acceptance state is exactly the one used in Surface.fast.
The other accumulators provide statistics only. -/
def profile49 (path : String) : IO Unit := do
  let began ← IO.monoMsNow
  let plan := Extended.time49
  let p := problem 1
  let L := laws p
  let file ← IO.FS.Handle.mk path .read
  let mut s := Surface.beginScan p plan.marks plan.cuts Extended.clock49
  let mut n := 0
  let mut rows := 0
  let mut maxQ : ℚ := 0
  let mut maxV : ℚ := 0
  let mut gap : ℚ := 0
  repeat
    let line ← file.getLine
    if line.isEmpty then break
    let g ← NewtonFile.readPanel file line
    let some next := Surface.fastAdvance L (1/2500) s g
      | throw <| IO.userError s!"rejected step {n+1} at {s.1.box.time}"
    s := next
    maxQ := max maxQ g.dq
    maxV := max maxV g.dv
    gap := if n = 0 then g.gap else min gap g.gap
    rows := rows + g.pos.1.1.length
    n := n + 1
    if n = 1 || n % 50 == 0 then
      IO.eprintln s!"checked {n} at {s.1.box.time}, turns left {s.1.pending.length}, boundaries left {s.2.pending.length}, ms={(←IO.monoMsNow)-began}"
  let some b := Surface.finishScan p plan.finish (1/2500) (1/10^50) (1/10^50) plan.marks plan.cuts Extended.clock49 s
    | throw <| IO.userError "missing visits, separation tests or final requirements"
  IO.eprintln s!"accepted {n} sections, ms={(←IO.monoMsNow)-began}"
  IO.println s!"end {n} {b.time} {b.eq} {b.ev} {rows}"
  IO.println s!"global {gap} {maxQ} {maxV}"
  NewtonFile.emit b.q
  NewtonFile.emit b.v
  emitCounts plan.marks
  for w in List.ofFn Extended.clock49 do
    IO.println s!"cross {w.a} {w.b} {w.c} {w.d}"

/-- One check applies to the whole input box. See Newton.Family.replay and uniform. -/
def checkFamily (plan : Family.Request) (path : String) : IO Unit := do
  let began ← IO.monoMsNow
  let file ← IO.FS.Handle.mk path .read
  let mut s := plan.initial
  let mut n := 0
  let mut rows := 0
  let mut maxQ : ℚ := 0
  let mut maxV : ℚ := 0
  let mut gap : ℚ := 0
  repeat
    let line ← file.getLine
    if line.isEmpty then break
    let g ← NewtonFile.readPanel file line
    let some next := plan.next s g
      | throw <| IO.userError s!"rejected step {n+1} at {s.box.time}"
    s := next
    maxQ := max maxQ g.dq
    maxV := max maxV g.dv
    gap := if n = 0 then g.gap else min gap g.gap
    rows := rows + g.pos.1.1.length
    n := n + 1
    if n = 1 || n % 50 == 0 then
      IO.eprintln s!"checked {n} at {s.box.time}, turns left {s.pending.length}, boundaries left {s.sweep.pending.length}, ms={(←IO.monoMsNow)-began}"
  let some b := plan.finish s
    | throw <| IO.userError "missing visits, separation tests or final requirements"
  IO.eprintln s!"accepted {n} sections, ms={(←IO.monoMsNow)-began}"
  IO.println s!"end {n} {b.time} {b.eq} {b.ev} {rows}"
  IO.println s!"global {gap} {maxQ} {maxV}"
  NewtonFile.emit b.q
  NewtonFile.emit b.v
  emitCounts plan.marks
  for w in List.ofFn plan.brackets do
    IO.println s!"cross {w.a} {w.b} {w.c} {w.d}"

/-- All event modes require complete coverage and separation between visits. -/
def checkStudy (plan : Family.Study) (path columns : String) : IO Unit := do
  let began ← IO.monoMsNow
  let file ← IO.FS.Handle.mk path .read
  let matrices ← IO.FS.Handle.mk columns .read
  let mut s := plan.beginState
  let mut n := 0
  let mut rows := 0
  let mut maxQ : ℚ := 0
  let mut maxV : ℚ := 0
  let mut gap : ℚ := 0
  repeat
    let line ← file.getLine
    if line.isEmpty then break
    let g ← NewtonFile.readPanel file line
    let packet : Transport.Bundle := ⟨g,←NewtonFile.readFrame matrices⟩
    let some next := plan.next s packet
      | throw <| IO.userError s!"rejected step {n+1} at {s.track.box.time}"
    s := next
    maxQ := max maxQ g.dq
    maxV := max maxV g.dv
    gap := if n = 0 then g.gap else min gap g.gap
    rows := rows + g.pos.1.1.length
    n := n + 1
    if n = 1 || n % 50 == 0 then
      IO.eprintln s!"checked {n} at {s.track.box.time}, turns left {s.track.pending.length}, boundaries left {s.track.sweep.pending.length}, ms={(←IO.monoMsNow)-began}"
  unless (←matrices.getLine).isEmpty do throw <| IO.userError "trailing response columns"
  let some b := plan.finish s
    | throw <| IO.userError "missing visits, separation tests or final requirements"
  IO.eprintln s!"accepted {n} sections, {n*21} columns, ms={(←IO.monoMsNow)-began}"
  IO.println s!"end {n} {b.time} {b.eq} {b.ev} {rows}"
  IO.println s!"global {gap} {maxQ} {maxV}"
  NewtonFile.emit b.q
  NewtonFile.emit b.v
  emitCounts plan.job.marks
  for w in List.ofFn plan.job.brackets do
    IO.println s!"cross {w.a} {w.b} {w.c} {w.d}"


/-- Check two genuine panels and change the trajectory, the linear
response, the force constants and the claimed error range separately. -/
def testStudy (plan : Family.Study) (path columns : String) : IO Unit := do
  let file ← IO.FS.Handle.mk path .read
  let matrices ← IO.FS.Handle.mk columns .read
  let read := fun _ : Unit => do
    let g ← NewtonFile.readPanel file (←file.getLine)
    let packet : Transport.Bundle := ⟨g,←NewtonFile.readFrame matrices⟩
    pure packet
  let b ← read ()
  let c ← read ()
  let s := plan.beginState
  let forward := plan.next
  let two := fun row => (forward s row).bind (fun t => forward t c)
  let some expected := two b | throw <| IO.userError "rejected genuine first two steps"
  unless expected.count == 2 do throw <| IO.userError "step count"
  let bad := panelChanges b.g c.g
  for (label,g) in bad do reject label (forward s {b with g := g}).isSome
  reject "second step first" (forward s c).isSome
  reject "duplicate" ((forward s b).bind (fun t => forward t b)).isSome
  reject "swapped responses" (two {b with columns := c.columns}).isSome
  let L := Family.gravityLaw
  let γ := plan.job.floor
  let K := plan.weight
  let S := plan.scale
  let δ := 7 * plan.job.radius
  let j := plan.job
  for P in [{L with a := L.a+1/1000}, {L with b := L.b-1/1000}, {L with c := L.c+1/1000}] do
    reject "changed gravitational product" (Transport.step K S P δ γ s b).isSome
  let enlarged := Transport.beginState S δ (Family.seed (plan.job.radius*4))
    j.marks j.cuts j.brackets
  reject "larger starting uncertainty" (forward enlarged b).isSome
  reject "excessive separation" (Transport.step K S L δ (b.g.gap+1) s b).isSome
  let change := fun (j : Transport.Axis) (v : Transport.Column) =>
    {b with columns := Transport.tab (fun i => if i=j then v else b.col i)}
  let e := b.col (0,0)
  let broken := {e with pos := (([],e.pos.1.2),e.pos.2)}
  reject "zero response" (forward s (change (0,0) broken)).isSome
  let add := fun (v : List ℤ) => Local.plus v [0,0,(b.g.scale:ℤ)]
  let twist := {e with pos := ((add e.pos.1.1,e.pos.1.2),e.pos.2)}
  reject "correct start, wrong quadratic" (two (change (0,0) twist)).isSome
  let d₀ := b.col (6,0)
  let hidden := {d₀ with poles := (add d₀.poles.1,d₀.poles.2)}
  reject "altered pole, same endpoint map" (two (change (6,0) hidden)).isSome
  reject "early final time" (plan.finish expected).isSome
  IO.println s!"accepted two steps, rejected {bad.length+12} changes"

def main (args : List String) : IO Unit := do
  if let ["predict-12",path] := args then return ← checkFamily Family.exact12 path
  if let ["box-tests-12",path] := args then return ← testFamily Family.box12 path
  if let ["box-tests-49",path] := args then return ← testFamily Family.box49 path
  if let ["transport-tests-12",path,cols] := args then return ← testStudy Family.wideStudy path cols
  if let ["table-tests-12",path,cols] := args then return ← testStudy Family.sharpStudy path cols
  if let ["transport-tests-49",path,cols] := args then return ← testStudy Family.distantStudy path cols
  if let ["transport-12",path,cols] := args then return ← checkStudy Family.wideStudy path cols
  if let ["table-12",path,cols] := args then return ← checkStudy Family.sharpStudy path cols
  if let ["transport-49",path,cols] := args then return ← checkStudy Family.distantStudy path cols
  if let ["family-12",path] := args then return ← checkFamily Family.box12 path
  if let ["family-49",path] := args then return ← checkFamily Family.box49 path
  if let ["profile-49",path] := args then return ← profile49 path
  if let ["stream-49",path] := args then return ← stream49 path
  if let ["24-controls",path] := args then return ← controls path Extended.time24.marks
  if let ["49-controls",path] := args then return ← controls path Extended.time49.marks
  if let ["challenge",path] := args then return ← NewtonFile.challenge path
  if let ["controls",path] := args then return ← controls path records
  if let ["nominal-controls",path] := args then return ← controls path Nominal.list
  let (mode,path) ← match args with
    | [path] => pure ("positions",path)
    | [mode,path] =>
      if ["seven","nominal","24","49","profile-12"].contains mode then pure (mode,path)
      else throw <| IO.userError "unknown mode"
    | _ => throw <| IO.userError "usage: RunTwelve.lean [seven|nominal|24|49|stream-49|profile-12|profile-49|family-12|family-49|box-tests-12|box-tests-49|predict-12|challenge|controls|nominal-controls|24-controls|49-controls] witness.wtn or [transport-12|transport-49|table-12|transport-tests-12|transport-tests-49|table-tests-12] witness.wtn response.var"
  let start ← IO.monoMsNow
  let gs ← NewtonFile.readAll path
  IO.eprintln s!"read {gs.length} sections, ms={(←IO.monoMsNow)-start}"
  let result := match mode with
    | "profile-12" => Extended.profile12 gs
    | "24" => Extended.accept Extended.time24 gs
    | "49" => Extended.precise Extended.time49 gs
    | "seven" => sevenCheck gs
    | "nominal" => Nominal.complete gs
    | _ => twelve gs
  let some b := result | throw <| IO.userError s!"{mode} certificate rejected"
  IO.eprintln s!"accepted {gs.length} sections, ms={(←IO.monoMsNow)-start}"
  NewtonFile.report gs b
  if mode == "seven" then emitCounts records
  if mode == "nominal" then emitCounts Nominal.list
  if mode == "24" then emitCounts Extended.time24.marks
  if mode == "49" then emitCounts Extended.time49.marks
  if mode == "profile-12" then
    emitCounts records
    for w in List.ofFn Extended.clock12 do
      IO.println s!"cross {w.a} {w.b} {w.c} {w.d}"
