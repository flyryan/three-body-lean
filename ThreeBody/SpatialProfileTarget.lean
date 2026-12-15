module

public import ThreeBody.SpatialProfileNormalize

/-! # Fractions of the actual limiting separation on the perturbed orbit -/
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
/-- For a positive b less than one we look for visits to the fraction
b² of the actual late pericenter distance on each orbit. -/
def target (b : ℝ) (f : ℝ → Triple3) := b^2*liminf (lengthAt f) atTop

lemma target_ratio (g : Laws H c) (hu : Tendsto u atTop (𝓝[>] H.tuned))
    (G : ∀ j, Sweep (φ (u j)) (u j)) (b : ℝ) :
    Tendsto (fun j => target b (G j).f/(u j-H.tuned)^2) atTop
      (𝓝 (b^2*quadratic H)) := by
  have hh := late_ratio H g.smooth (hu.mono_right (nhdsGT_le_nhdsNE _)) G
  simpa only [target,mul_div_assoc,quadratic,response] using hh.const_mul (b^2)

lemma target_limit (g : Laws H c) (hu : Tendsto u atTop (𝓝[>] H.tuned))
    (G : ∀ j, Sweep (φ (u j)) (u j)) (b : ℝ) :
    Tendsto (fun j => target b (G j).f) atTop (𝓝 0) := by
  have hz := ((hu.mono_right nhdsWithin_le_nhds).sub_const H.tuned).pow 2
  rw [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)] at hz
  have hh := (target_ratio g hu G b).mul hz
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [hu.eventually self_mem_nhdsWithin] with j hj
  exact div_mul_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr (ne_of_gt hj)))

lemma weighted_target (g : Laws H c) (hu : Tendsto u atTop (𝓝[>] H.tuned))
    (G : ∀ j, Sweep (φ (u j)) (u j)) (b : ℝ)
    (hx : Tendsto (fun j => bias (u j-H.tuned) (v j)) atTop (𝓝 x)) :
    Tendsto (fun j => (weight (u j-H.tuned) (v j))^2*target b (G j).f) atTop
      (𝓝 (quadratic H*(b*x)^2)) := by
  have hh := (hx.pow 2).mul (target_ratio g hu G b)
  rw [show quadratic H*(b*x)^2=x^2*(b^2*quadratic H) by ring]
  refine hh.congr' ?_
  filter_upwards [hu.eventually self_mem_nhdsWithin] with j hj
  have hs := sub_ne_zero.mpr (ne_of_gt hj : u j ≠ H.tuned)
  rw [bias,mul_pow,mul_assoc,mul_div_cancel₀ _ (pow_ne_zero 2 hs)]

end Tidal.Shooting.Slow.Profile

end ThreeBody.Space
