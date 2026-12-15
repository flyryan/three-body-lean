import ThreeBody.SpatialKeplerExample
import ThreeBody.SpaceFlyoutPartition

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

inductive Question where
  | annulus
  | negative
  | bounded

def evaluate (q : Question) (p : Problem) : Mode → Bool :=
  let run (launch step search : Problem → ℕ → Bool) (probe : Problem → ℚ → ℕ → Bool) :=
    fun (mode : Mode) => match mode with
    | .launch bits => launch p bits
    | .step n => step p n
    | .search n => search p n
    | .probe u bits => probe p u bits
  match q with
  | .annulus => run Detect.launch Detect.step Detect.search Detect.inspectAt
  | .negative => run Depart.launch Depart.step Depart.search Depart.inspectAt
  | .bounded => run Enclosures.Partition.launch Enclosures.Partition.step
      Enclosures.Partition.search Enclosures.Partition.inspectAt

def report (question : Question) (line : String) (index : ℕ) (mode : Mode) : IO Unit := do
  let fields := (line.replace "\t" " " |>.splitOn " ").filter (!·.isEmpty)
  unless fields.length == 22 do
    throw <| IO.userError s!"query {index} needs 22 numbers, got {fields.length}"
  let q := (← fields.mapM parse).toArray
  let p : Problem := ⟨q[0]!,q[1]!,q[2]!,q[3]!,bodies q 4,bodies q 13⟩
  unless p.Valid do throw <| IO.userError "positive masses and gravity and three distinct positions required"
  let status := if !evaluate question p mode then "inconclusive" else
    match question with
    | .annulus => "escape"
    | .negative => "escape (BC collisions allowed)"
    | .bounded => "escape (BC bounded, collisions allowed)"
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

def ejectionExamples : IO Unit := do
  let p := initialCase 16 1 0
  let borderline := initialCase 12 1 0
  let z := initialCase 16 1 (1/4)
  expect "negative energy, zero pair spin" (Depart.launch p 64) true
  expect "the six comparisons fail here" (Detect.launch p 64) false
  expect "nonzero pair spin in three dimensions" (Depart.launch z 64) true
  expect "low outward speed" (Depart.launch (initialCase 16 (1/4) 0) 64) false
  expect "too close for test" (Depart.launch borderline 96) false
  expect "moving inward" (Depart.launch (initialCase 16 (-1) 0) 64) false
  expect "positive energy" (Depart.launch (initialCase 16 4 0) 64) false
  expect "at rest" (Depart.launch {p with V := 0} 64) false
  expect "shifted and boosted frame" (Depart.launch {p with
    X := (![7,12,2],![13/2,-4,2],![15/2,-4,2]),
    V := (![3,6,7],![3,5,7],![3,5,7])} 64) true
  expect "invalid G" (Depart.launch {p with g := -1} 64) false
  expect "invalid mass" (Depart.inspectAt {p with c := 0} 0 64) false
  expect "singular input" (Depart.launch {p with X := 0} 64) false
  expect "negative endpoint" (Depart.inspectAt p (-1) 64) false
  expect "positive endpoint" (Depart.inspectAt p 1 64) false
  expect "outside disk" (Depart.inspectAt p (101/100) 64) false
  expect "exact launch through lifted variables" (Depart.inspectAt p 0 96) true
  expect "forward disk argument" (Depart.inspectAt p (1/128) 64) true
  expect "backward disk argument" (Depart.inspectAt p (-1/256) 64) true
  expect "finite stage zero" (Depart.step p 0) true
  expect "no certificate at rest" (Depart.step {p with V := 0} 0) false
  expect "cumulative short circuit" (Depart.search p 5) true
  IO.println "PASS 21 cases"

def boundedExamples : IO Unit := do
  let p := initialCase 16 1 0
  let borderline := initialCase 12 1 0
  let z := initialCase 16 1 (1/4)
  expect "negative energy, zero pair spin" (Enclosures.Partition.launch p 64) true
  expect "the annulus test excludes this launch" (Detect.launch p 64) false
  expect "nonzero pair spin in three dimensions" (Enclosures.Partition.launch z 64) true
  expect "low outward speed" (Enclosures.Partition.launch (initialCase 16 (1/4) 0) 64) false
  expect "too close for test" (Enclosures.Partition.launch borderline 96) false
  expect "moving inward" (Enclosures.Partition.launch (initialCase 16 (-1) 0) 64) false
  expect "positive energy" (Enclosures.Partition.launch (initialCase 16 4 0) 64) true
  expect "at rest" (Enclosures.Partition.launch {p with V := 0} 64) false
  expect "shifted and boosted frame" (Enclosures.Partition.launch {p with
    X := (![7,12,2],![13/2,-4,2],![15/2,-4,2]),
    V := (![3,6,7],![3,5,7],![3,5,7])} 64) true
  expect "invalid G" (Enclosures.Partition.launch {p with g := -1} 64) false
  expect "invalid mass" (Enclosures.Partition.inspectAt {p with c := 0} 0 64) false
  expect "singular input" (Enclosures.Partition.launch {p with X := 0} 64) false
  expect "negative endpoint" (Enclosures.Partition.inspectAt p (-1) 64) false
  expect "positive endpoint" (Enclosures.Partition.inspectAt p 1 64) false
  expect "outside disk" (Enclosures.Partition.inspectAt p (101/100) 64) false
  expect "exact launch through lifted variables" (Enclosures.Partition.inspectAt p 0 96) true
  expect "forward disk argument" (Enclosures.Partition.inspectAt p (1/128) 64) true
  expect "backward disk argument" (Enclosures.Partition.inspectAt p (-1/256) 64) true
  expect "finite stage zero" (Enclosures.Partition.step p 0) true
  expect "no certificate at rest" (Enclosures.Partition.step {p with V := 0} 0) false
  expect "cumulative short circuit" (Enclosures.Partition.search p 5) true
  expect "positive energy, pair surplus fails" (Enclosures.Partition.launch (initialCase 16 4 3) 96) false
  expect "near borderline, below" (Enclosures.Partition.launch (initialCase (12 - 1/2^60) 1 0) 160) false
  let t := initialCase (12 + 1/2^60) 1 0
  expect "near borderline, unresolved" (Enclosures.Partition.launch t 32) false
  expect "near borderline, resolved" (Enclosures.Partition.launch t 160) true
  -- D² = (1599/160)² + (1/2)² = (1601/160)².
  -- K = 1/3 and U = G*(1 + 320/1601) = 1/3 exactly.
  let zero := {initialCase (1599/160) 1 0 with g := 1601/5763}
  expect "zero energy" (Enclosures.Partition.launch zero 96) true
  expect "zero in lifted coordinates" (Enclosures.Partition.inspectAt zero 0 96) true
  expect "negative-energy search skips zero" (Depart.launch zero 96) false
  expect "positive energy via disk probe" (Enclosures.Partition.inspectAt (initialCase 16 4 0) (1/64) 96) true
  expect "too much tangential energy" (Enclosures.Partition.launch
    {initialCase 16 4 0 with V := (![4,4,0],![0,0,0],![0,0,0])} 160) false
  IO.println "PASS 30 cases"

end EscapeCLI

open EscapeCLI

def main (args : List String) : IO Unit := do
  let (question,args) : Question × List String := match args with
    | "--contacts" :: rest => (.negative,rest)
    | "--bounded" :: rest => (.bounded,rest)
    | _ => (.annulus,args)
  if args == ["examples"] then
    match question with
    | .annulus => examples
    | .negative => ejectionExamples
    | .bounded => boundedExamples
    return
  let (file,mode) ← (match args with
    | [file,"launch",bits] => do pure (file,.launch (← number bits))
    | [file,"step",n] => do pure (file,.step (← number n))
    | [file,"search",n] => do pure (file,.search (← number n))
    | [file,"probe",arg,bits] => do
      let u ← parse arg
      unless |u| < 1 do throw <| IO.userError "disk argument must lie strictly between −1 and 1"
      pure (file,.probe u (← number bits))
    | _ => throw <| IO.userError "use RunEscape.lean [--contacts | --bounded] examples or supply an input file and launch bits, step n, search n, or probe q bits"
    : IO (String × Mode))
  let contents ← IO.FS.readFile file
  let mut index := 0
  for raw in contents.splitOn "\n" do
    let s := raw.trimAscii.toString
    unless s.isEmpty || s.startsWith "#" do
      index := index+1
      report question s index mode
  if index == 0 then throw <| IO.userError "empty query file"
