module

public import ThreeBody.SpatialMassProbeMillion
public import ThreeBody.SpaceSturmOrder

/-! # A binary search that records every query -/
@[expose] public section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace SplitSearch
open Rarity.Arc Rarity.MassBand Rarity.MassProbe
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}
variable {a d f w h z l o p : ℝ}
variable {m D X R : ℝ}
variable {L H P U A B J : ℕ}

/-- Search the half-open interval [lo,hi) for the first false answer. -/
structure Run where
  stop : ℕ
  trace : List ℕ
  deriving Repr

def scan (f : ℕ → Bool) : ℕ → ℕ → ℕ → Run
  | 0, lo, _ => ⟨lo,[]⟩
  | fuel+1, lo, hi =>
    if lo<hi then
      let m := (lo+hi)/2
      let next := if f m then scan f fuel (m+1) hi else scan f fuel lo m
      ⟨next.stop,m::next.trace⟩
    else ⟨lo,[]⟩

def Desc (f : ℕ → Bool) (lo hi : ℕ) : Prop :=
  ∀ i j, lo≤ i → i≤ j → j<hi → f j=true → f i=true

structure Spec (f : ℕ → Bool) (lo hi fuel : ℕ) (a : Run) : Prop where
  lower : lo≤a.stop
  upper : a.stop≤hi
  answer : ∀ i, lo≤ i → i<hi → (f i=true ↔ i<a.stop)
  budget : a.trace.length≤fuel
  inside : ∀ i ∈ a.trace, lo≤ i ∧ i<hi
  once : a.trace.Nodup

variable {F : ℕ → Bool} {lo hi fuel pivot : ℕ} {a : Run}

lemma done (F : ℕ → Bool) (lo fuel : ℕ) : Spec F lo lo fuel ⟨lo,[]⟩ := by
  constructor
  · exact le_rfl
  · exact le_rfl
  · intro i hl hu
    omega
  · exact Nat.zero_le _
  · simp
  · simp

lemma found (h : Desc F lo hi) (hl : lo≤pivot) (hu : pivot<hi)
    (he : F pivot=true) (j : Spec F (pivot+1) hi fuel a) :
    Spec F lo hi (fuel+1) ⟨a.stop,pivot::a.trace⟩ := by
  have hp := j.lower
  constructor
  · exact hl.trans ((Nat.le_succ _).trans hp)
  · exact j.upper
  · intro i hn hn'
    by_cases hi' : pivot < i
    · exact j.answer i hi' hn'
    exact iff_of_true (h i pivot hn (le_of_not_gt hi') hu he) (show i<a.stop by omega)
  · exact Nat.succ_le_succ j.budget
  · intro i hmem
    rcases List.mem_cons.mp hmem with rfl|hmem
    · exact ⟨hl,hu⟩
    have hm := j.inside i hmem
    omega
  exact List.nodup_cons.mpr ⟨fun ha => (Nat.lt_irrefl _) (j.inside _ ha).1,j.once⟩

end SplitSearch
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
