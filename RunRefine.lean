import ThreeBody.SpatialRibbonCorrections
open ThreeBody.Space.Newton.Ribbon.SevenRun
open ThreeBody.Space.Newton.Ribbon.Recover
open ThreeBody.Space.Newton.Ribbon.Sec.Refine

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

structure Targets where
  endTime : ℚ
  marks : List Report
  cuts : Fin (marks.length+1) → ℚ

def readMarks (path : String) : IO Targets := do
  let f ← IO.FS.Handle.mk path .read
  let [n,t] ← readLine f | throw <| IO.userError "number and time"
  let some N := n.toNat? | throw <| IO.userError "size"
  let cs ← (←readLine f).mapM number
  unless cs.length = N+1 do throw <| IO.userError "separator count"
  let mut marks := []
  for _ in [:N] do
    let [i,l,r,d,e] ← readLine f | throw <| IO.userError "expected 5 fields"
    let label ← match i with
      | "12" => pure Pair.ab
      | "23" => pure Pair.bc
      | "13" => pure Pair.ac
      | _ => throw <| IO.userError "pair"
    marks := Report.mk label (←number l) (←number r) (←number d) (←number e) :: marks
  unless (←f.getLine).isEmpty do throw <| IO.userError "trailing records"
  return ⟨←number t,marks.reverse,fun j => cs[j.val]?.getD 0⟩

end NewtonFile

open Enclosures.TestFlight (problem)

/-- Read and check a reference trajectory. The caller can also specify
the query that must have been used to generate this particular sample. -/
private def integrate (base : String) (want : Option (ℚ × ℕ)) :
    IO (ℚ × ℕ × (Index → ℚ)) := do
  let u ← IO.FS.Handle.mk (base ++ ".key") .read
  let [m,prec] ← NewtonFile.readLine u | throw <| IO.userError "multiplier and bits"
  unless (← u.getLine).isEmpty do throw <| IO.userError "trailing arguments"
  let r ← NewtonFile.number m
  let some k := prec.toNat? | throw <| IO.userError "invalid precision"
  unless k ≤ 4096 && |r| ≤ 2 do throw <| IO.userError "invalid parameters"
  if let some (anchor,bits) := want then
    unless r == anchor && k == bits do
      throw <| IO.userError "wrong multiplier or precision for this correction"
  let start ← IO.monoMsNow
  let path := base ++ ".wtn"
  let d ← NewtonFile.readMarks (base ++ ".visits")
  unless d.endTime = 12 && Ribbon.Sec.Refine.ready k d.marks do
    throw <| IO.userError "incorrect range or excessive measurement widths"
  let γ : ℚ := 1/128
  let eQ : ℚ := 1/2^k
  let eV := eQ
  let p := problem r
  let L := laws p
  let f ← IO.FS.Handle.mk path .read
  let mut s := Scan.start p d.marks d.cuts
  let mut n := 0
  repeat
    let head ← f.getLine
    if head.isEmpty then break
    let g ← NewtonFile.readPanel f head
    let some state := Scan.step L γ s g
      | throw <| IO.userError s!"rejected panel {n} at {s.box.time}"
    s := state
    n := n+1
    if n == 1 || n % 50 == 0 then
      IO.eprintln s!"checked {n} at {s.box.time}, marks left {s.pending.length}, ms={(←IO.monoMsNow)-start}"
  let some _ := Scan.finish p d.endTime γ eQ eV d.marks d.cuts s
    | throw <| IO.userError "missing events, cuts or terminal requirements"
  IO.eprintln s!"accepted {n} panels, ms={(←IO.monoMsNow)-start}"
  return (r,k,Ribbon.Sec.Refine.value d.marks)

private def bad {α} (msg : String) : IO α := throw <| IO.userError msg

private def number (s : String) : IO ℚ := do
  if s.length > 1024 then return ← bad "number too long"
  match s.splitOn "/" with
  | [a,b] =>
    let some n := a.toInt? | return ← bad "invalid numerator"
    let some d := b.toNat? | return ← bad "invalid denominator"
    if d == 0 then return ← bad "zero denominator"
    return (n:ℚ)/d
  | [_] =>
    match s.splitOn "." with
    | [a] =>
      let some n := a.toInt? | return ← bad "expected integer, fraction or decimal"
      return (n:ℚ)
    | [a,b] =>
      let some n := a.toInt? | return ← bad "expected integer before decimal point"
      let some d := b.toNat? | return ← bad "expected decimal digits"
      let tail : ℚ := d / (10:ℚ)^b.length
      return if a.startsWith "-" then (n:ℚ) - tail else (n:ℚ) + tail
    | _ => return ← bad "invalid decimal"
  | _ => return ← bad "invalid fraction"

private def tolerance (s : String) : IO ℚ := do
  let ε ← number s
  if ε < 0 then return ← bad "error must be nonnegative"
  return ε

private def idx (s : String) : IO Index := do
  let some i := s.toNat? | return ← bad "expected a slot in 0..13"
  if h : i < 14 then return ⟨i,h⟩
  return ← bad "slot outside 0..13"


/-- Read the measurements without the hidden multiplier. The caller supplies the
noise and domain bounds. Cached payloads require separate validation. -/
private def rowData (s : String) : IO (Index → ℚ) := do
  let a ← (s.trimAscii.toString.splitOn " ").mapM number
  if h : a.length = 14 then return fun i => a.get (i.cast h.symm)
  return ← bad "need exactly fourteen slots"

private def strategy (s : String) : IO Mode := do
  match s.trimAscii.toString.splitOn " " with
  | ["six"] => return .six
  | ["pair",i,j] =>
    let a ← idx i
    let b ← idx j
    if a == b then return ← bad "duplicate slot"
    return .pair a b
  | _ => return ← bad "mode mixed, six or pair i j"

private def reference (file : String) (anchor : ℚ) (k : ℕ) : IO (Index → ℚ) := do
  let h ← IO.FS.Handle.mk file .read
  let ["reference",r,p] := (← h.getLine).trimAscii.toString.splitOn " "
    | return ← bad "bad reference header"
  unless (← number r) = anchor && p.toNat? == some k do
    return ← bad "wrong multiplier or precision for this correction"
  let mut v := #[]
  for i in [:14] do
    let [j,val] := (← h.getLine).trimAscii.toString.splitOn " "
      | return ← bad "malformed reference"
    unless j.toNat? == some i do return ← bad "wrong slot"
    v := v.push (← number val)
  unless (← h.getLine).isEmpty do return ← bad "trailing reference"
  return fun i => v[i.val]?.getD 0

def main (args : List String) : IO Unit := do
  if let ["reference",base] := args then
    let (r,k,read) ← integrate base none
    IO.println s!"reference {r} {k}"
    for i in List.finRange 14 do
      IO.println s!"{i.val} {read i}"
    return
  let cached := args.head? == some "--cached"
  let path::refs := (if cached then args.drop 1 else args)
    | return ← bad "measurements and optional reference basenames"
  if cached then IO.eprintln "Using cached values. This invocation checks no trajectory."
  let inp ← IO.FS.Handle.mk path .read
  let rule := (← inp.getLine).trimAscii.toString
  let mix := rule == "mixed"
  let mode ← if mix then pure Mode.six else strategy rule
  let noise ← tolerance (← inp.getLine).trimAscii.toString
  let values := (← inp.getLine).trimAscii.toString.splitOn " "
  let labels := Finset.univ.filter fun i : Index => values[i.val]? != some "?"
  if mix && labels.card < 2 then return ← bad "mixed needs two or more measurements"
  let line := values.map (fun v => if mix && v == "?" then "0" else v)
  let f ← rowData (String.intercalate " " line)
  unless (← inp.getLine).isEmpty do return ← bad "trailing measurement"
  let mut p := if mix then mixed labels f else mode.result 72 f
  let mut b := 60
  IO.println s!"estimate {b} {p}"
  for file in refs do
    let v ← if cached then reference file (clip p) (precision b) else do
      let (_,_,read) ← integrate file (some (clip p,precision b))
      pure read
    p := if mix then Calibrate.correct labels b p f v
      else ThreeBody.Space.Newton.Ribbon.Sec.Refine.next mode b p f v
    b := b+21
    IO.println s!"estimate {b} {p}"
  let err := 1/(2:ℚ)^b+75012032*noise
  IO.println s!"interval {max (-2) (p-err)} {min 2 (p+err)} {err}"
  IO.println s!"request {clip p} {precision b}"
