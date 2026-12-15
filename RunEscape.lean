import ThreeBody.SpatialKeplerExample

/-! Test the escape of A from the pair B,C. See docs/Detector.md. -/
open ThreeBody.Space ThreeBody.Space.Enclosures
open Tidal.Scattering (initialCase)

namespace EscapeCLI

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
  | launch (bits : ℕ)
  | step (stage : ℕ)
  | search (last : ℕ)
  | probe (q : ℚ) (bits : ℕ)

def number (s : String) : IO ℕ := do
  let some n := s.toNat? | throw <| IO.userError s!"expected a nonnegative integer, got {s}"
  return n

def report (line : String) (index : ℕ) (mode : Mode) : IO Unit := do
  let fields := (line.replace "\t" " " |>.splitOn " ").filter (!·.isEmpty)
  unless fields.length == 22 do
    throw <| IO.userError s!"query {index} needs 22 numbers, got {fields.length}"
  let q := (← fields.mapM parse).toArray
  let p : Problem := ⟨q[0]!,q[1]!,q[2]!,q[3]!,bodies q 4,bodies q 13⟩
  unless p.Valid do throw <| IO.userError "positive masses and gravity and three distinct positions required"
  let result ← match mode with
    | .launch bits => pure (Detect.launch p bits)
    | .step n => pure (Detect.step p n)
    | .probe u bits => pure (Detect.inspectAt p u bits)
    | .search n => pure (Detect.search p n)
  let status := if result then "escape" else "inconclusive"
  IO.println s!"query {index} A from BC {status}"
  (← IO.getStdout).flush

def expect (label : String) (b expected : Bool) : IO Unit := do
  IO.println s!"{label}  {b}"
  (← IO.getStdout).flush
  unless b == expected do throw (IO.userError "Unexpected detector result")

def examples : IO Unit := do
  let p := initialCase (128/15) 5 1
  let passed := initialCase 9 5 1
  expect "accepted at launch" (Detect.launch passed 32) true
  expect "the exact boundary now" (Detect.launch p 128) false
  expect "at rest" (Detect.launch {p with V := 0} 64) false
  expect "coincident bodies" (Detect.launch {p with X := 0} 32) false
  expect "invalid mass" (Detect.inspectAt {p with b := 0} (1/256) 96) false
  expect "reversed outward speed" (Detect.launch (initialCase 9 (-5) 1) 32) false
  expect "zero pair spin" (Detect.launch (initialCase 9 5 0) 32) false
  expect "unbound pair" (Detect.launch (initialCase 90 10 3) 64) false
  expect "gravity sign" (Detect.launch {passed with g := -1} 64) false
  expect "disk endpoint" (Detect.inspectAt p (-1) 32) false
  expect "outside the disk" (Detect.inspectAt p (3/2) 32) false
  expect "exactly at disk 0" (Detect.inspectAt p 0 96) false
  expect "disk -1/256" (Detect.inspectAt p (-1/256) 96) false
  expect "disk 1/256" (Detect.inspectAt p (1/256) 96) true
  expect "smaller increment" (Detect.inspectAt p (1/2^64) 128) true
  expect "same point with insufficient precision" (Detect.inspectAt p (1/2^64) 32) false
  expect "stage zero" (Detect.step p 0) false
  expect "stage one" (Detect.step p 1) true
  expect "stage two" (Detect.step p 2) false
  expect "monotone search through two" (Detect.search p 2) true
  expect "affirmative shortcut" (Detect.step passed 0) true
  IO.println "PASS 21 cases"

end EscapeCLI

open EscapeCLI

def main (args : List String) : IO Unit := do
  if args == ["examples"] then
    examples
    return
  let (file,mode) ← (match args with
    | [file,"launch",bits] => do pure (file,.launch (← number bits))
    | [file,"step",n] => do pure (file,.step (← number n))
    | [file,"search",n] => do pure (file,.search (← number n))
    | [file,"probe",arg,bits] => do
      let u ← parse arg
      unless |u| < 1 do throw <| IO.userError "disk argument must lie strictly between −1 and 1"
      pure (file,.probe u (← number bits))
    | _ => throw <| IO.userError "use RunEscape.lean examples or supply an input file and launch bits, step n, search n, or probe q bits"
    : IO (String × Mode))
  let contents ← IO.FS.readFile file
  let mut index := 0
  for raw in contents.splitOn "\n" do
    let s := raw.trimAscii.toString
    unless s.isEmpty || s.startsWith "#" do
      index := index+1
      report s index mode
  if index == 0 then throw <| IO.userError "empty query file"
