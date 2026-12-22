import ThreeBody.WaveSevenField
import ThreeBody.SpaceFlyoutReduceBinder
import Std.Data.TreeMap.Basic

/-! Regenerate the checkable Lean source downstream of the seventh-order field.
The module names, numerical workload limits and layout follow the published
WaveSevenExport.lean and kernel7.py. No stored coefficient schedule is read.
Every item on stdout belongs to a source beginning with a file marker. -/

open ThreeBody.Space.Tidal.Shooting.Wave Sparse
open ThreeBody.Space.Tidal.Shooting.Reduce
namespace Recover

/-- Divide each homogeneous term into the same units of kernel work. -/
def width : ℕ → ℕ
  | 7 => 480
  | 6 => 260
  | 5 => 44
  | 4 | 3 => 11
  | _ => 4

structure Piece where
  input : Series
  dense : Series
  drift : Jet

def split (P : Series) : List Piece := Id.run do
  let mut pieces := #[]
  for b in P.data do
    let w := width b.order
    let mut ts := b.row.data
    for _ in [:ts.length] do
      if ts.isEmpty then break
      let p := Series.term b.order ⟨ts.take w⟩
      pieces := pieces.push ⟨p, condense p, subtotal Seven.conf Seven.rates p⟩
      ts := ts.drop w
  return pieces.toList

abbrev Keys := Std.TreeMap (ℕ × Mode) ℕ
  (fun a b => if a.1 = b.1 then compare a.2 b.2 else compare a.1 b.1)

/-- Equal powers and modes must go to the same cancellation test. -/
def label (ps : List Series) : Keys × ℕ := Id.run do
  let mut counts : Keys := {}
  for p in ps do
    for b in p.data do
      for t in b.row.data do
        counts := counts.alter (b.order, t.mode) (fun z => some (z.getD 0 + 1))
  let mut tags : Keys := {}
  let mut tag := 0
  let mut size := 0
  for (key, n) in counts.toList do
    if size > 0 && size + n > 1560 then
      tag := tag + 1
      size := 0
    tags := tags.insert key tag
    size := size + n
  return (tags, tag + 1)

def signed (q : ℤ) := if q < 0 then "(" ++ toString q ++ ")" else toString q

def listing (xs : List String) := "[\n  " ++ String.intercalate ",\n  " xs ++ "]"

def terms (ts : List Term) := listing <| ts.map fun t =>
  let m := t.mode
  s!"term {m.a} {m.b} {m.c} {m.d} {signed m.e} {m.k} {m.i.toNat} {signed t.coeff.num} {t.coeff.den}"

def table (tags : Keys) (S : Series) : String := listing <| S.data.map fun b =>
  let value (t : Term) := tags.getD (b.order, t.mode) 0
  let groups := b.row.data.splitBy fun x y => value x == value y
  let bs := groups.filterMap fun
    | [] => none
    | t::ts => some s!"({value t},⟨{terms (t::ts)}⟩)"
  s!"⟨{b.order},{listing bs}⟩"

def literal (suffix : String) (s : Series) : String :=
  let rows := listing <| s.data.map fun b => s!"entry {b.order} {terms b.row.data}"
  s!"def l{suffix} : Jet := tile 0 1 {rows}\n\n"

def digits (i : ℕ) := (if i < 10 then "00" else if i < 100 then "0" else "") ++ toString i

def frame := "ThreeBody.Space.Tidal.Shooting.Reduce.Seven"

def write (title : String) (imports : List String) (s : String) : IO Unit := do
  IO.println s!"-- FILE WaveSeven{title}.lean\nmodule\n"
  for i in imports do
    let dep := if i.startsWith "ThreeBody." then i else "ThreeBody.WaveSeven" ++ i
    IO.println s!"public import {dep}"
  IO.print "
@[expose] public section
open ThreeBody.Space ThreeBody.Space.Tidal.Shooting.Wave
open Sparse Numerical ThreeBody.Space.Tidal.Shooting.Reduce
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

"
  IO.println s!"namespace {frame}\n\n{s}\n\nend {frame}"

def cell (tags : Keys) (i : ℕ) (p : Piece) : IO Unit :=
  write ("Cell" ++ digits i) ["Field", "ThreeBody.SpaceFlyoutReduceBinder"] <|
    literal s!"input{i}" p.input ++ literal s!"view{i}" p.dense ++
    s!"def part{i} : Parcel :=
  ⟨linput{i}.series,lview{i}.series,{table tags p.drift.series},
    {signed p.drift.error.num}/{p.drift.error.den}⟩

theorem cell{i} : (part{i}).Good conf rates := by
  apply Parcel.check <;> decide +kernel"

/-- The same bisection for the sum and the proof of its derivative. -/
def link (op base : String) (start n : ℕ) : String :=
  if _ : n < 2 then base ++ toString start
  else
    let l := link op base start (n/2)
    let r := link op base (start+n/2) (n-n/2)
    s!"({op} {l} {r})"
termination_by n
decreasing_by all_goals omega

def cells (i n : ℕ) := (List.range n).map (fun j => "Cell" ++ digits (i+j))

def stack (tags : Keys) (n : ℕ) : IO Unit :=
  write "Stack" (cells 0 n)
    s!"def combined := {link "link" "part" 0 n}

theorem all_cells : combined.Good conf rates :=
  {link "link_good" "cell" 0 n}

def gravity : Ledger := {table tags Seven.rates.force.series}
def entries := gravity ++ combined.book

theorem good_force : equal rates.force ⟨body gravity,rates.force.error⟩ = true := by
  decide +kernel

theorem cost_sign : 0 ≤ rates.force.error + combined.cost := by decide +kernel

theorem price : tailCost conf (rates.force.error+combined.cost) ≤ 19/10^17 := by
  decide +kernel"

def balance (n : ℕ) : IO Unit := do
  for i in [:n] do
    write ("Cut" ++ digits i) ["Stack"]
      s!"theorem check{i} : erased entries {i} = true := by decide +kernel"
  let chain := String.join <| (List.range n).map fun i => s!"lower check{i} (\n    "
  let trail := String.ofList (List.replicate n ')')
  write "Balance" ((List.range n).map fun i => "Cut" ++ digits i)
    s!"theorem no_more : exhausted entries {n} = true := by decide +kernel

theorem zero : Clean entries 0 :=
  {chain}cleared no_more{trail}

def loose : Numerical.Formula := ⟨combined.dense,19/10^17⟩

theorem loose_bound : Priced conf loose :=
  from_books dynamics all_cells good_force zero degree cost_sign price"

def views (start : ℕ) (ps : List Piece) : IO String := do
  let n := ps.length
  let title := s!"View{start}T{start+n-1}"
  let combined := link "link" "part" start n
  let s := ps.flatMap (·.dense.data)
  let w := (s.map (·.row.data.length)).sum
  let (imports,pf) ← if _ : n < 2 ∨ w ≤ 1470 then
      pure (cells start n ++ ["ThreeBody.SpaceFlyoutReduceDigest"],s!"(View.self ({combined}).dense)")
    else do
      let left ← views start (ps.take (n/2))
      let right ← views (start+n/2) (ps.drop (n/2))
      pure ([left,right],s!"(View.join proof{left} proof{right})")
  write title imports <| literal title (trim ⟨s⟩) ++
    s!"theorem proof{title} : View ({combined}).dense l{title}.series :=\n  {pf}.shrink (by decide +kernel)"
  return title
termination_by ps.length
decreasing_by all_goals simp only [List.length_take,List.length_drop]; omega

def emit : IO Unit := do
  let ps := split (Propose.make Seven.conf Seven.rates)
  let (tags, n) := label (Seven.rates.force.series :: ps.map (·.drift.series))
  for p in ps, i in [:ps.length] do cell tags i p
  stack tags ps.length
  balance n
  let finalName ← views 0 ps
  write "Seal" ["Balance",finalName]
    s!"def formula : Numerical.Formula := ⟨l{finalName}.series,19/10^17⟩

theorem bound : Priced conf formula :=
  quoted loose_bound proof{finalName}"

end Recover

def main : IO Unit := Recover.emit
