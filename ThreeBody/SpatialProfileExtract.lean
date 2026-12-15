module

public import ThreeBody.SpatialProfileNormalize

/-! # Extracting the unique cancellation time from the profile -/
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
/-- Relative smallness in the bounded variable forces ordinary
convergence, including when the unscaled arguments might diverge. -/
lemma extract (ha : 0 < a)
    (h : Tendsto (fun j => (u j-a)/(1+|u j|)) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 a) := by
  have ht := h.abs
  rw [abs_zero] at ht
  have he := ht.const_mul (2*(1+a))
  rw [mul_zero] at he
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ he
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with j hj
  have hp : 0 < 1+|u j| := by positivity
  rw [abs_div,abs_of_pos hp,div_lt_iff₀ hp] at hj
  have hh : 1+|u j| ≤ 2*(1+a) := by
    have hl := abs_sub_le (u j) a 0
    rw [sub_zero,sub_zero,abs_of_pos ha] at hl
    linarith only [hl,hj]
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hp,←mul_div_assoc,le_div_iff₀ hp,mul_comm]
  exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)

lemma rescaled (a δ t : ℝ) (ht : 0 < t) :
    bias δ t-a*(1-|bias δ t|) = (δ*t^2-a)/(1+|δ*t^2|) := by
  rw [←time_part _ ht,bias,weight,abs_mul,abs_of_pos (show 0 < t^2 by positivity)]
  have hp : 0 < 1+|δ| * t^2 := by positivity
  field_simp

end Tidal.Shooting.Slow.Profile

end ThreeBody.Space
