module

public import ThreeBody.SpatialPrefixSide

/-! # There are at most two remaining possibilities per nonfree signature -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)

open Counts
namespace Prefix

variable {J : Coeff} {j : Data} {b : ℝ × ℝ × ℝ}
variable {X Y Z : Trial t}

set_option maxHeartbeats 850000 in
lemma Aligned.fifteen (h : Aligned i j) (hr : Rel i j) : i.c15=j.c15 := by
  rcases h with ⟨hz,hw,hy⟩|⟨hz,hw,hy⟩
  · rw [Data.c15,Data.c15,hz,hw,hy,hr.size,hr.cusp,hr.speed,hr.total,hr.single,
      hr.radial,hr.signed]
  rw [Data.c15,Data.c15,hz,hw,hy,hr.size,hr.cusp,hr.speed,hr.total,hr.single,
    hr.radial,hr.signed]
  ring

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1400000 in
lemma Aligned.sixteen (h : Aligned i j) (hr : Rel i j) : i.c16=j.c16 := by
  rcases h with ⟨hz,hw,hy⟩|⟨hz,hw,hy⟩
  · rw [Data.c16,Data.c16,hz,hw,hy,hr.cusp,hr.speed,hr.total,hr.single,
      hr.radial,hr.signed,hr.mix]
  rw [Data.c16,Data.c16,hz,hw,hy,hr.cusp,hr.speed,hr.total,hr.single,
    hr.radial,hr.signed,hr.mix]
  ring

abbrev KeyType := (ℝ × ℝ × ℝ) × Bool
def key (i : Data) : KeyType := (signatureOf i,side i)

/-- At most two completions per signature outside the free case. -/
lemma complete (hi : MatchAt J n i) (hj : MatchAt J n j)
    (hf : ¬Free n i) (hs : key i=key j) :
    ∀ m≤16, i.coefficient m=j.coefficient m := by
  have hr := rel hi hj (congrArg Prod.fst hs)
  have he := aligned hi hj hr hf (congrArg Prod.snd hs)
  intro m hm
  by_cases hn : m≤n
  · exact (hi.agrees m hn).trans (hj.agrees m hn).symm
  obtain rfl|rfl : m=15 ∨ m=16 := by have := hi.low;omega
  · exact he.fifteen hr
  exact he.sixteen hr

open Turning

lemma keys : Limits (fun k => ∃ i, MatchAt J n i ∧ key i=k) 240 := by
  obtain ⟨s,hs,h⟩ := Counts.list (J:=J)
  refine ⟨s ×ˢ (Finset.univ : Finset Bool),?_,?_⟩
  · rw [Finset.card_product,Finset.card_univ,Fintype.card_bool]
    omega
  rintro k ⟨i,hi,rfl⟩
  exact Finset.mem_product.mpr ⟨h _ ⟨i,hi.eight,rfl⟩,Finset.mem_univ _⟩

end Prefix
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
