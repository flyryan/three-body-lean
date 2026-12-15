module

public import ThreeBody.SpatialWeightFourth

/-! # Almost all successes in the atomless example occur on the first pass -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Weight
open Variation Spacing Tube Wait MeasureTheory
variable {k l b T s t δ ρ c a z h R ε C : ℝ} {φ w : ℝ → ℝ} {H : Curve φ} {E U : Set ℝ}
variable {μ : Measure ℝ} [IsFiniteMeasure μ]
lemma delayed (H : Curve φ) (hR : R ≤ 1) :
    (mixture H).real (late φ 1 R) ≤ 25*volume.real (close φ R) := by
  have hs : adjust H ⁻¹' late φ 1 R ∩ source = ∅ := by
    apply eq_empty_of_forall_notMem
    intro u h
    have hk : adjust H u ∈ late φ 1 R := h.1
    exact hk.2 (mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨Nat.zero_lt_one,positive_side H hR hk.1⟩⟩)
  have hm := (measurable_close H hR).diff (measurable_within H 1 R)
  rw [mixture_real H (show MeasurableSet (late φ 1 R) from hm),hs,measureReal_empty,add_zero]
  exact mul_le_mul_of_nonneg_left (measureReal_mono
    (inter_subset_left.trans sdiff_subset) (close_finite φ R)) (by norm_num)

lemma delayed_limit (g : Laws H c) :
    Tendsto (fun R => conditional (mixture H) φ (late φ 1 R) R) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (shrink g) ?_ ?_
  · exact Eventually.of_forall fun _ => div_nonneg measureReal_nonneg measureReal_nonneg
  filter_upwards [mixed_bounds H,self_mem_nhdsWithin,
    hsmall.eventually (gt_mem_nhds zero_lt_one)] with R h hr hs
  have hr' : 0 < R := hr
  refine (div_le_div_of_nonneg_left measureReal_nonneg (by positivity) h.1).trans ?_
  refine (div_le_div_of_nonneg_right (delayed H hs.le) (by positivity)).trans ?_
  rw [mul_div_mul_left _ _ (show (25:ℝ) ≠ 0 by norm_num)]

theorem first_pass (g : Laws H c) :
    Tendsto (fun R => conditional (mixture H) φ (within φ 1 R) R) (𝓝[>] 0) (𝓝 1) := by
  let _ := mixture_prob H
  have ht := (delayed_limit g).const_sub 1
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [mixed_bounds H,self_mem_nhdsWithin] with R h hr
  have hr' : 0 < R := hr
  have hm : 0 < (mixture H).real (close φ R) :=
    lt_of_lt_of_le (by positivity) h.1
  unfold conditional late
  rw [measureReal_sdiff (within_close H _ _) (measurable_within H _ _),one_sub_div hm.ne',
    sub_sub_cancel]

end Tidal.Shooting.Slow.Weight

end ThreeBody.Space
