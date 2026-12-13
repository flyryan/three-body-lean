module

public import ThreeBody.SpatialFrame

/-! # A continuous position record and an intrinsic test for its open time interval -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

lemma spread_zero (M : Masses) : M.spread (0:Triple3) = 0 := by
  simp [Masses.spread,Masses.relative]

lemma ordinary_zero : ¬ Sundman.ordinary (0:Triple3) := by
  intro h
  have hd := h.1
  simp [leftGap] at hd

lemma live_of_ordinary (h : Sundman.ordinary (orbit M e z t)) : t ∈ lifetime M e z := by
  by_contra hn
  rw [orbit,ite_eq_right hn] at h
  exact ordinary_zero h

lemma live_of_spread (h : 0 < M.spread (orbit M e z t)) : t ∈ lifetime M e z := by
  by_contra hn
  rw [orbit,ite_eq_right hn,spread_zero] at h
  exact lt_irrefl _ h

namespace Run
variable (H : Run M e z)
include H

theorem domain_test : t ∈ lifetime M e z ↔ 0 < M.spread (orbit M e z t) := by
  refine ⟨fun h => ?_,live_of_spread⟩
  rw [inside h]
  exact H.positive t

lemma future_cont (ht : 0 ≤ t) : ContinuousAt (orbit M e z) t := by
  by_cases h : t ∈ lifetime M e z
  · exact H.orbit_cont h
  have ht' : ∀ u ∈ lifetime M e z, u ≤ t := by
    intro u hu
    exact le_of_not_gt fun ha => h (H.live_interval.out (at_zero _ _ _) hu ⟨ht,ha.le⟩)
  have hb : BddAbove (lifetime M e z) := ⟨t,fun _ ha => ht' _ ha⟩
  have hm : tip M e z ≤ t := csSup_le ⟨0,at_zero _ _ _⟩ ht'
  have hz (u : ℝ) (hu : tip M e z ≤ u) : orbit M e z u = 0 := by
    apply ite_eq_right
    rintro ⟨s,rfl⟩
    exact (H.below_tip hb s).not_ge hu
  rcases hm.eq_or_lt with eq|lt'
  · rw [←eq,continuousAt_iff_continuous_left_right]
    constructor
    · exact (H.end_cont hb _ (right_mem_Icc.mpr (H.positive_tip hb).le)).mono_of_mem_nhdsWithin
        (inter_mem (mem_nhdsWithin_of_mem_nhds (le_mem_nhds (H.positive_tip hb)))
          self_mem_nhdsWithin)
    exact continuousWithinAt_const.congr (fun u hu => hz u hu) (hz _ le_rfl)
  exact continuousAt_const.congr (eventually_of_mem (le_mem_nhds lt') fun u hu => (hz u hu).symm)

theorem all_cont : Continuous (orbit M e z) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  rcases le_total 0 t with h|h
  · exact H.future_cont h
  have hh := (H.past.future_cont (neg_nonneg.mpr h)).comp (continuousAt_id.neg (x := t))
  simpa only [Function.comp_def,H.past_positions,id_eq,neg_neg] using hh

lemma neutral (ht : t ∈ lifetime M e z) :
    M.center (orbit M e z t) = 0 ∧ M.center (speed M e z t) = 0 := by
  rw [inside ht,place,speed]
  exact ⟨(H.valid _).center,vel_center _ _⟩

end Run

end ThreeBody.Space
