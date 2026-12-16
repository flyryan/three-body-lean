module

public import ThreeBody.SpatialScaleLimits

/-! # How often two genuinely different size records can agree -/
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
open Sides
open scoped RealInnerProductSpace
namespace QuotientTest

/-- Count only simultaneous observations, never the arbitrary values of
an extension outside a lifetime. -/
def coincidences (M N : Masses) (D F : Set ℝ) (f g : ℝ → Triple3) :=
  {t | t ∈ D ∩ F ∧ inertiaAt M f t=inertiaAt N g t}

section
variable (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
  (hp : Sundman.ordinary P) (hq : Sundman.ordinary Q)
  (hn : ¬Signal.SameRecord M N D F f g)
include H K hp hq hn

lemma no_accumulation (ht : t ∈ D ∩ F) :
    ¬AccPt t (𝓟 (coincidences M N D F f g)) := by
  intro ha
  apply hn
  apply Signal.from_samples H K hp hq ht
  rw [frequently_nhdsWithin_iff]
  exact (accPt_iff_frequently.mp ha).mono fun _ hu => ⟨hu.2.2,hu.1⟩

theorem finite_on {A : Set ℝ} (ha : IsCompact A) (hd : A ⊆ D ∩ F) :
    (A ∩ coincidences M N D F f g).Finite := by
  by_contra hinf
  obtain ⟨t,ht,hl⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf ha inter_subset_left
  apply no_accumulation H K hp hq hn (hd ht)
  exact accPt_iff_frequently.mpr
    ((accPt_iff_frequently.mp hl).mono fun _ hu => ⟨hu.1,hu.2.2⟩)

theorem countable_coincidences : (coincidences M N D F f g).Countable := by
  have h : IsDiscrete (coincidences M N D F f g) := by
    apply isDiscrete_iff_nhdsNE.mpr
    exact fun _ ht => not_neBot.mp (no_accumulation H K hp hq hn ht.1)
  let := isDiscrete_iff_discreteTopology.mp h
  exact Set.countable_coe_iff.mp (TopologicalSpace.separableSpace_iff_countable.mp inferInstance)

end

end QuotientTest

end ThreeBody.Space.Tidal.LongRange.Impact
