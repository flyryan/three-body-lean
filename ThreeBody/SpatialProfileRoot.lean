module

public import ThreeBody.SpatialProfileExtract

/-! # Zero error in the profile identifies the clock, even for signed launch errors -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Profile
open Variation Spacing Tube Wait
open Depth (Pass)
open BoundedPair (lengthAt)
variable {k l b T s t δ ρ c a z h R ε C D P Q : ℝ} {φ : ℝ → ℝ} {H : Curve φ}
variable {x y N B : ℝ} {i : ℕ → ℕ}
variable {u v w : ℕ → ℝ} {G : ∀ j, Sweep (φ (u j)) (u j)}
lemma cancel_time (ha : 0 < a) (hq : 0 < Q)
    (hv : Tendsto v atTop atTop)
    (hr : Tendsto (fun j => (weight (u j) (v j))^2*w j) atTop (𝓝 0))
    (he : Tendsto (fun j => residual Q a (u j) (v j) (w j)) atTop (𝓝 0)) :
    Tendsto (fun j => u j*(v j)^2) atTop (𝓝 a) := by
  have hh := (hr.sub he).div_const Q
  rw [sub_zero,zero_div] at hh
  have hz : Tendsto (fun j => ((u j*(v j)^2-a)/(1+|u j*(v j)^2|))^2) atTop (𝓝 0) := by
    refine hh.congr' ?_
    filter_upwards [hv.eventually (eventually_gt_atTop 0)] with j hj
    rw [normalize _ _ _ _ _ hj,sub_sub_cancel,rescaled _ _ _ hj,mul_div_cancel_left₀ _ hq.ne']
  apply extract ha
  have ht := hz.sqrt
  simp only [Real.sqrt_zero,Real.sqrt_sq_eq_abs] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [sub_zero,Real.norm_eq_abs] using ht

end Tidal.Shooting.Slow.Profile

end ThreeBody.Space
