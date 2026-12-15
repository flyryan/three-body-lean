module

public import ThreeBody.SpatialTubeSafe

/-! # A scale-free comparison using only flights of positive clearance -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Tube
open Variation Spacing MeasureTheory
variable {k l b T s t δ ρ c a : ℝ} {φ : ℝ → ℝ}
variable {H : Curve φ}

lemma dilation (ha : 0 < a) :
    Tendsto (fun r : ℝ => a*r) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hsmall.const_mul a,?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos ha hr

theorem ratio (g : Laws H c) (ha : 0 < a) :
    Tendsto (fun R : ℝ => volume.real (safe H (a^3*R))/volume.real (safe H R))
      (𝓝[>] 0) (𝓝 a) := by
  have hp := (quadratic_bounds H g.smooth).1
  have hc := g.positive
  have hd : 0 < 3*(c/quadratic H)^((1:ℝ)/3) := by positivity
  have h₁ := close_length g
  have h₂ := h₁.comp (dilation (pow_pos ha 3))
  have ht := (h₂.div h₁ hd.ne').mul_const a
  rw [div_self hd.ne',one_mul] at ht
  have he : (a^3)^((1:ℝ)/3) = a := by
    rw [←Real.rpow_natCast_mul ha.le,show ((3:ℕ):ℝ)*((1:ℝ)/3) = 1 by norm_num,Real.rpow_one]
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R hr
  have hr' : 0 < R := hr
  have hn := visits H R hr'
  rw [same_length] at hn
  simp only [Function.comp_apply,Pi.div_apply,same_length,Real.mul_rpow (pow_pos ha 3).le hr'.le,he]
  field_simp

theorem eighth (g : Laws H c) :
    Tendsto (fun R : ℝ => volume.real (safe H (R/8))/volume.real (safe H R))
      (𝓝[>] 0) (𝓝 (1/2)) := by
  refine (ratio g (show (0:ℝ) < 1/2 by norm_num)).congr fun R => ?_
  rw [show (1/2:ℝ)^3*R = R/8 by ring]

end Tidal.Shooting.Slow.Tube

end ThreeBody.Space
