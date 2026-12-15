module

public import ThreeBody.SpatialProfileRoot
public import ThreeBody.SpatialProfileEarly
public import ThreeBody.SpatialProfileUniform

/-! # Every exceptionally close physical visit has the same leading date -/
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
lemma vanishing (hu : Tendsto u atTop (𝓝 H.tuned))
    (G : ∀ j, Sweep (φ (u j)) (u j)) (hd : ∀ᶠ j in atTop, u j ≠ H.tuned)
    (hr : Tendsto (fun j => lengthAt (G j).f (v j)/(u j-H.tuned)^2) atTop (𝓝 0)) :
    Tendsto (fun j => lengthAt (G j).f (v j)) atTop (𝓝 0) := by
  have hz := hr.mul ((hu.sub_const H.tuned).pow 2)
  rw [zero_mul] at hz
  refine hz.congr' ?_
  filter_upwards [hd] with j hj
  exact div_mul_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr hj))

lemma low_small (H : Curve φ) (G : ∀ j, Sweep (φ (u j)) (u j))
    (hv : ∀ᶠ j in atTop, 0 ≤ v j) (hd : ∀ᶠ j in atTop, u j ≠ H.tuned)
    (hr : Tendsto (fun j => lengthAt (G j).f (v j)/(u j-H.tuned)^2) atTop (𝓝 0)) :
    Tendsto (fun j => (weight (u j-H.tuned) (v j))^2*low (G j).f (v j))
      atTop (𝓝 0) := by
  apply squeeze_zero' _ _ hr
  · filter_upwards [hv] with j hj
    obtain ⟨s,_,he⟩ := observed_min (G j) hj
    rw [←he]
    exact mul_nonneg (sq_nonneg _) (norm_nonneg _)
  filter_upwards [hd] with j hj
  have hh := abs_le.mpr (bias_range (u j-H.tuned) (v j))
  have hb := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs,one_pow,bias,mul_pow] at hb
  rw [le_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hj)),mul_right_comm]
  exact (mul_le_mul_of_nonneg_left (observed_le (G j).f
    (show v j ∈ Icc (v j) (v j+10) from ⟨le_rfl,by linarith⟩))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans (mul_le_of_le_one_left (norm_nonneg _) hb)

end Tidal.Shooting.Slow.Profile

end ThreeBody.Space
