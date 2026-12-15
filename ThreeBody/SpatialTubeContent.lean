module

public import ThreeBody.SpatialTubeLimit

/-! # Neighborhood length for an arbitrary velocity tolerance -/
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

lemma root_tends {d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    Tendsto (fun r : ℝ => (r/c)^d) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have hz := (Real.continuousAt_rpow_const 0 d (.inr hd.le)).tendsto
    rw [Real.zero_rpow hd.ne'] at hz
    refine hz.comp ?_
    simpa using hsmall.div_const c
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact Real.rpow_pos_of_pos (div_pos hr hc) _

lemma power_scale {A : ℝ → ℝ} {m n : ℕ} {L : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hA : Tendsto (fun h : ℝ => A (c*h^m)/h^n) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun r : ℝ => A r/r^((n:ℝ)/m)) (𝓝[>] 0) (𝓝 (L/c^((n:ℝ)/m))) := by
  have hm' : 0 < (m:ℝ) := by positivity
  have ht := root_tends hc (show (0:ℝ) < 1/m by positivity)
  refine ((hA.comp ht).div_const _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : 0 < r := hr
  have hd : 0 < r/c := by positivity
  simp only [Function.comp_apply]
  rw [←Real.rpow_mul_natCast hd.le (1/(m:ℝ)) m,one_div,inv_mul_cancel₀ hm'.ne',
    Real.rpow_one,mul_div_cancel₀ _ hc.ne',←Real.rpow_mul_natCast hd.le _ n,
    show (m:ℝ)⁻¹ * n = n/(m:ℝ) by ring,Real.div_rpow hr'.le hc.le]
  field_simp

lemma coefficient (hc : 0 < c) :
    3*c/c^((2:ℝ)/3) = 3*c^((1:ℝ)/3) := by
  rw [div_eq_iff (by positivity),mul_assoc,←Real.rpow_add hc]
  norm_num

/-- One-dimensional Lebesgue measure in the launch coordinate. -/
theorem content (g : Laws H c) :
    Tendsto (fun ρ : ℝ => volume.real (tube H ρ) / ρ^((2:ℝ)/3))
      (𝓝[>] 0) (𝓝 (3*c^((1:ℝ)/3))) := by
  rw [←coefficient g.positive]
  have hl := power_scale (A:=fun r => volume.real (tube H r)) (m:=3) (n:=2)
    (by decide) g.positive (scaled g)
  norm_num at hl
  exact hl

end Tidal.Shooting.Slow.Tube

end ThreeBody.Space
