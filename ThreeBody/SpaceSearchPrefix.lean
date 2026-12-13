module

public import ThreeBody.SpaceSearchBounded

/-! # One materialized rational input prefix per search level -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Search

structure Prefix where
  time : ℚ
  table : Array Vector

def Prefix.atRow (u : Prefix) (j : ℕ) : Vector := u.table.getD j 0

structure Prefix.Good (u : Prefix) (a : ℕ → Sphere) (T : ℝ) (n k : ℕ) : Prop where
  size : n ≤ u.table.size
  time : |T - (u.time:ℝ)| ≤ (noise k:ℝ)
  coeff : ∀ j < n, ∀ i, |sample (a j) i - (u.atRow j i:ℝ)| ≤ (noise k:ℝ)

def Supply (s : ℕ → Prefix) (a : ℕ → Sphere) (T : ℝ) : Prop :=
  ∀ n, (s n).Good a T n (bits n)

/-- This local oracle closes over an existing table. It has no dependency
on the generator that produced the table. -/
def Prefix.localData (u : Prefix) : Oracle :=
  ⟨fun _ => u.time,fun _ => u.atRow⟩

/-- One user-supplied bracket and precision, with no extra stage search. -/
def Prefix.trial (u : Prefix) (m : Weights) (ε : ℚ) (b : Box) : Option Packet :=
  if b.N ≤ u.table.size ∧ check u.localData ε b = true then
    some (issue u.localData m b)
  else none

variable {v : ℝ → Sphere} {a : ℕ → Sphere} {T : ℝ}
  {o : Oracle} {b : Box} {ε : ℚ}
variable {M : Masses} {m : Weights} {p : Packet} {n k j d : ℕ}
  {s : ℕ → Prefix} {u : Prefix}

lemma Prefix.Good.toAt (hg : u.Good a T b.N b.k) : AccurateAt u.localData a T b :=
  ⟨hg.time,hg.coeff⟩

theorem Prefix.trial_iff :
    u.trial m ε b = some p ↔
      b.N ≤ u.table.size ∧ check u.localData ε b = true ∧ issue u.localData m b = p := by
  simp only [Prefix.trial]
  split <;> simp_all

theorem Prefix.trial_spec (hm : Reliable m M) (hg : u.Good a T b.N b.k)
    (h : u.trial m ε b = some p) :
    p.AccurateFor M a T ∧ p.verify ε = some p.output := by
  obtain ⟨_,hc,rfl⟩ := Prefix.trial_iff.mp h
  exact ⟨packet_accurate hg.toAt (hm b.k),issue_passes hc m⟩

theorem Prefix.trial_pass (hg : u.Good a T b.N b.k)
    (hc : check u.localData ε b = true) (m : Weights) :
    u.trial m ε b = some (issue u.localData m b) :=
  Prefix.trial_iff.mpr ⟨hg.size,hc,rfl⟩

end Search

end ThreeBody.Space
