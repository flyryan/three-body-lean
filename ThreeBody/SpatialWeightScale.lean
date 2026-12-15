module

public import ThreeBody.SpatialWeightSampling

/-! # Changing between velocity radius and distance scale -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Weight
open Variation Spacing Tube Wait MeasureTheory
variable {k l b T s t δ ρ c a z h R ε C : ℝ} {φ w : ℝ → ℝ} {H : Curve φ} {E U : Set ℝ}
variable {μ : Measure ℝ}
lemma power {d : ℝ} (hd : 0 < d) :
    Tendsto (fun r : ℝ => r ^ d) (𝓝[>] 0) (𝓝[>] 0) := by
  simpa using root_tends (by norm_num : (0:ℝ)<1) hd

lemma square : Tendsto (fun r : ℝ => r^2) (𝓝[>] 0) (𝓝[>] 0) := by
  simpa only [Real.rpow_two] using
    power (by norm_num : (0:ℝ)<2)

lemma radius {b : ℝ} (hb : 0 < b) :
    Tendsto (fun R : ℝ => b*√R) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using hsmall.sqrt.const_mul b
  filter_upwards [self_mem_nhdsWithin] with R hr
  exact mul_pos hb (Real.sqrt_pos.mpr hr)

lemma root_ratio :
    Tendsto (fun R : ℝ => √R / R^((1:ℝ)/3)) (𝓝[>] 0) (𝓝 0) := by
  have hp := power (by norm_num : (0:ℝ) < 1/2-1/3)
  refine (tendsto_nhdsWithin_iff.mp hp).1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R hr
  have hR : 0 < R := hr
  rw [Real.rpow_sub hR,Real.sqrt_eq_rpow]

lemma isolated_scale {x : ℝ}
    (hm : Tendsto (fun r : ℝ => μ.real (Icc (x-r) (x+r))/r^((2:ℝ)/3))
      (𝓝[>] 0) (𝓝 0)) (hb : 0 < b) :
    Tendsto (fun R : ℝ => μ.real (Icc (x-b*√R) (x+b*√R))/R^((1:ℝ)/3))
      (𝓝[>] 0) (𝓝 0) := by
  have ht := (hm.comp (radius hb)).mul_const (b^((2:ℝ)/3))
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R hr
  have hR : 0 < R := hr
  simp only [Function.comp_apply]
  rw [Real.mul_rpow hb.le (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,
    ← Real.rpow_mul hR.le,show (1:ℝ)/2*(2/3) = 1/3 by norm_num]
  field_simp

end Tidal.Shooting.Slow.Weight

end ThreeBody.Space
