module

public import ThreeBody.SpatialWeightFirst

/-! # An atomless counterexample to the cube root law -/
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
lemma shrink (g : Laws H c) :
    Tendsto (fun R => volume.real (close φ R)/R^((1:ℝ)/4)) (𝓝[>] 0) (𝓝 0) := by
  have hp := (tendsto_nhdsWithin_iff.mp (power (show (0:ℝ) < 1/3-1/4 by norm_num))).1
  have ht := (close_length g).mul hp
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R hr
  have hr' : 0 < R := hr
  rw [Real.rpow_sub hr']
  field_simp

lemma mixed_bounds (H : Curve φ) :
    ∀ᶠ R : ℝ in 𝓝[>] 0,
      25*R^((1:ℝ)/4) ≤ (mixture H).real (close φ R) ∧
      (mixture H).real (close φ R) ≤ 25*(volume.real (close φ R)+2*R^((1:ℝ)/4)) := by
  have ht := (tendsto_nhdsWithin_iff.mp (power (by norm_num : (0:ℝ) < 1/4))).1
  filter_upwards [self_mem_nhdsWithin,total H,
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/50))] with R hr h hs
  have hr' : 0 < R := hr
  have hx : close φ R ⊆ interval := fun _ hk => abs_le.mp hk.1
  have hf : volume (adjust H ⁻¹' close φ R ∩ source) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono inter_subset_right)
  have hl := measureReal_mono (sampled_lower H hr' hs.le) hf
  have hu := measureReal_mono (μ:=volume) (sampled_upper H hr') measure_Icc_lt_top.ne
  rw [Real.volume_real_Icc,sub_zero,max_eq_left (by positivity)] at hl hu
  rw [mixture_real H h.1,inter_eq_left.mpr hx]
  have hh : 0 ≤ volume.real (close φ R) := measureReal_nonneg
  constructor <;> linarith

theorem fourth (g : Laws H c) :
    ∀ᶠ R : ℝ in 𝓝[>] 0, (mixture H).real (close φ R) ∈
      Icc (25*R^((1:ℝ)/4)) (51*R^((1:ℝ)/4)) := by
  filter_upwards [mixed_bounds H,self_mem_nhdsWithin,
    (shrink g).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/25))] with R h hr hh
  have hr' : 0 < R := hr
  rw [div_lt_iff₀ (by positivity)] at hh
  exact ⟨h.1,by linarith only [h.2,hh]⟩

end Tidal.Shooting.Slow.Weight

end ThreeBody.Space
