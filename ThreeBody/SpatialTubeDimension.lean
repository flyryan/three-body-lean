module

public import ThreeBody.SpatialTubeContent

/-! # Minkowski dimension of the closed set of zero-clearance velocities -/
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

lemma logarithm {f : ℝ → ℝ} {d C : ℝ} (hc : 0 < C)
    (h : Tendsto (fun r : ℝ => f r/r^d) (𝓝[>] 0) (𝓝 C)) :
    Tendsto (fun r : ℝ => Real.log (f r)/Real.log r) (𝓝[>] 0) (𝓝 d) := by
  have hz := ((Real.continuousAt_log hc.ne').tendsto.comp h).neg.div_atTop
    (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have ht := hz.add_const d
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin,h.eventually (lt_mem_nhds hc),
    hsmall.eventually (gt_mem_nhds zero_lt_one)] with r hr hf hr'
  have hr₀ : 0 < r := hr
  have hr₁ := (Real.log_neg hr₀ hr').ne
  have hpow := (Real.rpow_pos_of_pos hr₀ d).ne'
  have hh : f r ≠ 0 := by
    intro hz'
    simp [hz'] at hf
  simp only [Function.comp_apply,Real.log_div hh hpow,Real.log_rpow hr₀]
  field_simp
  ring

/-- The dimension defined by one minus the logarithmic exponent
of the volume of the ρ-neighborhood in ℝ. -/
theorem minkowski_dimension (g : Laws H c) :
    Tendsto (fun ρ : ℝ => 1-Real.log (volume.real (tube H ρ))/Real.log ρ)
      (𝓝[>] 0) (𝓝 (1/3)) := by
  have hc := g.positive
  have ht := (logarithm (f:=fun r => volume.real (tube H r))
    (by positivity) (content g)).const_sub 1
  norm_num at ht
  exact ht

end Tidal.Shooting.Slow.Tube

end ThreeBody.Space
