import ThreeBody.SpatialDirectCertificate
import ThreeBody.SpaceArithRat
import ThreeBody.SpaceArithTable
import ThreeBody.SpaceSearchBounded
import ThreeBody.SpaceWeight

/-! Read the finite coefficient tables for numerical regression tests. -/
open ThreeBody.Space ThreeBody.Space.Search
namespace PacketTest

def slot : Coord → ℕ
  | .inl (i,j,k) => 12*i.val + 4*j.val + k.val
  | .inr i => 24 + i.val

structure Batch where
  label : String
  N : ℕ
  k : ℕ
  f : ℚ
  g : ℚ
  tol : ℚ
  coeff : ℕ → Search.Vector
  tests : Array (ℚ × ℚ × ℚ × Array ℚ)

def row (s : String) (cols : ℕ) : IO (Array ℤ) := do
  let vs := s.trimAscii.toString.splitOn " "
  unless vs.length = cols do
    throw <| IO.userError s!"expected {cols} entries, found {vs.length}"
  let mut a := #[]
  for x in vs do
    let some n := x.toInt? | throw <| IO.userError "bad integer"
    a := a.push n
  return a

def fraction (ns : Array ℤ) (i : ℕ) : IO ℚ := do
  let d := ns[2*i+1]!
  unless 0 < d do throw <| IO.userError "nonpositive denominator"
  return (ns[2*i]! : ℚ) / d

def read (path : String) : IO Batch := do
  let ts := ((← IO.FS.readFile path).trimAscii.toString.splitOn "\n").toArray
  unless ts.size > 0 do throw <| IO.userError "empty table"
  let ns ← row ts[0]! 5
  let N := ns[0]!.toNat
  let k := ns[1]!.toNat
  let res := ns[2]!.toNat
  let ref := ns[3]!.toNat
  let count := ns[4]!.toNat
  unless ns.all (· ≥ 0) && N == 72 && k == 550 && res == 552 && ref == 160 && count == 3 && ts.size == 2 + N + 2*count do
    throw <| IO.userError "unexpected dimensions"
  let pars ← row ts[1]! 6
  let den := (2:ℚ)^res
  let mut rows : Array (Array ℚ) := #[]
  for i in [:N] do
    let ns ← row ts[i+2]! 26
    rows := rows.push <| ns.map fun (n : ℤ) => (n:ℚ)/den
  let mut tests := #[]
  for i in [:count] do
    let ns ← row ts[2+N+2*i]! 6
    let vals ← row ts[3+N+2*i]! 9
    tests := tests.push (← fraction ns 0,← fraction ns 1,← fraction ns 2,
      vals.map fun (n : ℤ) => (n:ℚ)/2^ref)
  let frozen := rows
  return ⟨path,N,k,← fraction pars 0,← fraction pars 1,← fraction pars 2,
    fun m j => if m < N then (frozen[m]!)[slot j]! else 0,tests⟩

def Batch.oracle (batch : Batch) (t : ℚ) : Oracle :=
  ⟨fun _ => t, fun _ => batch.coeff⟩

def coords (x : Positions) : Array ℚ :=
  #[x.1 0,x.1 1,x.1 2,x.2.1 0,x.2.1 1,x.2.1 2,x.2.2 0,x.2.2 1,x.2.2 2]

end PacketTest

open PacketTest

def replay (batch : Batch) : IO Unit := do
  for (t,l,r,expected) in batch.tests do
    let b : Box := ⟨l,r,batch.N,batch.k⟩
    let o := batch.oracle t
    let p := packet o b batch.f batch.g
    let some answer := p.verify batch.tol |
      throw <| IO.userError s!"rejected valid bracket for {batch.label} at {t}"
    let x := coords answer
    for j in [:9] do
      unless |x[j]! - expected[j]!| < (1:ℚ)/2^156 do
        throw <| IO.userError s!"position mismatch at coordinate {j}"
    -- This checks the arithmetic of each inequality with actual rational data.
    -- The bound on the actual coefficient errors is a separate input contract.
    let negatives := #[check o batch.tol {b with l := r,r := l},
      check o batch.tol {b with N := 1}, check o batch.tol {b with k := 0},
      check (batch.oracle (t+1)) batch.tol b, check o 0 b,
      check o batch.tol {b with r := 1}]
    unless negatives.all (· == false) do
      throw <| IO.userError s!"negative control accepted at {t}"
    IO.println s!"{batch.label} t={t} PASS 9 coordinates, {negatives.size} controls"

-- Search the same interval every time, without a hint about the impact.
def find (batch : Batch) (t : ℚ) : Box :=
  scan (batch.oracle t) batch.tol batch.k ⟨-1/2,1/2,batch.N,batch.k⟩

def blindRun (batch : Batch) : IO Unit := do
  for (t,l,r,expected) in batch.tests do
    let o := batch.oracle t
    let b := find batch t
    let p := packet o b batch.f batch.g
    let some answer := p.verify batch.tol |
      throw <| IO.userError s!"blind search failed for {batch.label} at {t}"
    unless b.l < r && l < b.r do throw <| IO.userError "disjoint results"
    let xs := coords answer
    for j in [:9] do
      unless |xs[j]! - expected[j]!| < 2*batch.tol do
        throw <| IO.userError s!"coordinate mismatch at {j}"
    let bits := (b.r-b.l).den.log2
    IO.println s!"{batch.label} t={t} PASS width 2^(-{bits}) without a reference bracket"

-- Use only levels covered by the exported prefix and its error budget.
def adaptive (N k : ℕ) (o : Oracle) (tol f g : ℚ) : IO Packet := do
  let cap := 3
  unless stageOrder cap ≤ N && bits (stageOrder cap) ≤ k do
    throw <| IO.userError "insufficient coefficient table"
  let some p := forecastUpTo o (fun _ => (f,g)) tol cap |
    throw <| IO.userError "exhausted increasing precision schedule"
  return p

def automate (batch : Batch) : IO Unit := do
  for (t,l,r,expected) in batch.tests do
    let p ← adaptive batch.N batch.k (batch.oracle t) batch.tol batch.f batch.g
    let b := p.box
    let some answer := p.verify batch.tol |
      throw <| IO.userError s!"recheck failed for {batch.label} at {t}"
    unless b.l < r && l < b.r do throw <| IO.userError "disjoint results"
    let xs := coords answer
    for j in [:9] do
      unless |xs[j]! - expected[j]!| < 2*batch.tol do
        throw <| IO.userError s!"coordinate mismatch at {j}"
    let widthBits := (b.r-b.l).den.log2
    IO.println s!"{batch.label} t={t} PASS N={b.N} k={b.k} width=2^(-{widthBits})"

def weights : IO Unit := do
  for n in (List.range 13) ++ [24,72] do
    let t := Samples.weightTable n
    unless t.size == 10*n+1 do throw <| IO.userError "wrong table size"
    for j in [:t.size] do
      let q := t[j]!
      IO.println s!"{n} {j} {q.num} {q.den}"
    for j in [0,n,10*n] do
      unless t[j]! == Samples.weight n j do throw <| IO.userError "table and scalar disagree"
    for j in [10*n+1, 10*n+9] do
      let q := Samples.weight n j
      IO.println s!"{n} {j} {q.num} {q.den}"

namespace RationalTest
open ThreeBody.Space.Arithmetic


def indices : Array Coord := Id.run do
  let mut coords := #[]
  for i in List.finRange 2 do
    for j in List.finRange 3 do
      for k in List.finRange 4 do
        coords := coords.push (.inl (i,j,k))
  return coords ++ #[.inr 0,.inr 1]

structure Seed where
  nums : Params ℚ
  init : Coord → ℚ

def readSeed (s : String) : IO Seed := do
  let ns ← PacketTest.row s 68
  let mut a := #[]
  for i in [:34] do
    a := a.push (← PacketTest.fraction ns i)
  let p := a
  return ⟨⟨p[0]!,p[1]!,p[2]!,p[3]!,p[4]!,p[5]!,p[6]!,p[7]!⟩,
    fun i => p[8 + PacketTest.slot i]!⟩

def cases (path : String) : IO (List Seed) := do
  let data := (← IO.FS.readFile path).trimAscii.toString.splitOn "\n"
  unless data.length == 4 do throw <| IO.userError "expected four 26-coordinate seeds"
  unless indices.size == 26 && indices.toList.map PacketTest.slot == List.range 26 do
    throw <| IO.userError "wrong coordinate order"
  data.mapM readSeed

def emitRow (v : Coord → ℚ) : IO Unit := do
  let words := indices.toList.map fun i =>
    let a := v i
    s!"{a.num} {a.den}"
  IO.println (String.intercalate " " words)

def generate (path : String) (n : ℕ) : IO Unit := do
  for a in ← cases path do
    let f := vectorField rational a.nums (input a.init)
    emitRow (output f)
    let t := tabulate rational a.nums a.init n
    for k in [:n+1] do emitRow (t.entry k)

end RationalTest

namespace DyadicTest

open ThreeBody.Space.Arithmetic ThreeBody.Space.Enclosures RationalTest

def emit (xs : Array ℚ) : IO Unit := do
  IO.println (String.intercalate " " <| xs.toList.map fun x => s!"{x.num} {x.den}")

/-- All four seeds use masses 1, 2, 5. Supply a time and starting data only. -/
def run (path : String) : IO Unit := do
  let data ← cases path
  let c := Circuit.prepared
  for (a,id) in data.zipIdx do
    let init := fromFractions a.nums a.init
    let dt : ℚ := if id == 0 then 1/10^11 else 1/10^35
    let tol : ℚ := if id == 0 then 1/10^17 else 1/10^27
    unless (attemptRows c init.input 8 100 4).isNone do
      throw <| IO.userError "four working bits should have failed"
    for time in [-dt,0,dt] do
      let r : Request := ⟨init,known time,known (1/4),known (5/8)⟩
      let some p := r.upTo tol 3 | throw <| IO.userError s!"level limit at {id} {time}"
      let some answer := p.verify tol | throw <| IO.userError "certificate failed"
      let b := p.box
      unless b.N == stageOrder 1 || b.N == stageOrder 2 || b.N == stageOrder 3 do
        throw <| IO.userError "unexpected order"
      IO.println s!"{id} {b.N} {b.k}"
      emit #[p.time,b.l,b.r,p.f,p.g]
      emit (coords answer)
      for i in List.finRange b.N do emitRow (p.coeff i)

end DyadicTest

def main (args : List String) : IO Unit := do
  if let ["--dyadic",path] := args then return ← DyadicTest.run path
  if let ["--seed",path,degree] := args then
    let some n := degree.toNat? | throw <| IO.userError "degree must be a natural number"
    return ← RationalTest.generate path n
  if args == ["--weights"] then return ← weights
  if args.isEmpty then throw <| IO.userError "supply packet paths, --weights, --seed file degree, or --dyadic file"
  for path in args do
    let batch ← PacketTest.read path
    replay batch
    blindRun batch
    automate batch
  IO.println s!"All three checks passed on {args.length} coefficient tables."
