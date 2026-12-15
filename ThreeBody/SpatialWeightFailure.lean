module

public import ThreeBody.SpatialWeightInstant

/-! # The first-pass concentration breaks both calibrated laws -/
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
theorem above_cube_root (H : Curve φ) :
    Tendsto (fun R : ℝ => (mixture H).real (close φ R)/R^((1:ℝ)/3))
      (𝓝[>] 0) atTop := by
  have hs := (tendsto_inv_nhdsGT_zero (𝕜:=ℝ)).comp
    (power (show (0:ℝ) < 1/3-1/4 by norm_num))
  apply tendsto_atTop_mono' _ _ (hs.const_mul_atTop (show (0:ℝ)<25 by norm_num))
  filter_upwards [mixed_bounds H,self_mem_nhdsWithin] with R h hr
  have hr' : 0 < R := hr
  simp only [Function.comp_apply]
  rw [Real.rpow_sub hr',inv_div,←mul_div_assoc]
  exact div_le_div_of_nonneg_right h.1 (by positivity)

theorem concentration {A : ℝ → Set ℝ} (g : Laws H c) (h : Observation φ A b) :
    Tendsto (fun R => conditional (mixture H) φ (A R) R) (𝓝[>] 0) (𝓝 1) := by
  let _ := mixture_prob H
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (first_pass g) tendsto_const_nhds ?_ ?_
  · filter_upwards [h.postponed 1] with R hr
    apply div_le_div_of_nonneg_right _ measureReal_nonneg
    refine measureReal_mono ?_ (by finiteness)
    intro k hk
    by_contra hn
    exact (hr ⟨within_close H 1 R hk,hn⟩).2 hk
  filter_upwards [h.event] with R hr
  exact div_le_one_of_le₀ (measureReal_mono hr.2) measureReal_nonneg

theorem fails (g : Laws H c) : ¬Sparse H (mixture H) := by
  let _ := mixture_prob H
  intro hs
  have hr := (criterion g (by norm_num : (0:ℝ) ≤ 25) (mixture_flat H)).mpr hs
  exact not_tendsto_nhds_of_tendsto_atTop (above_cube_root H) _ hr

end Tidal.Shooting.Slow.Weight

end ThreeBody.Space
