module

public import ThreeBody.SpatialProfileTarget
public import ThreeBody.SpatialProfileBand

/-! # A strict separation between two observation bands survives passage to the limit -/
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
lemma separated (ha : 0 < a) (hb : 0 < b) (he : b < ε)
    (h : |x-a*(1-|x|)| ≤ b*x) (h' : ε*x ≤ |x-a*(1-|x|)|) : False := by
  have hx := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans h) hb
  rcases hx.eq_or_lt with hh|hh
  · rw [←hh] at h
    simp only [abs_zero,sub_zero,mul_one,zero_sub,abs_neg,abs_of_pos ha,mul_zero] at h
    exact ha.not_ge h
  exact (mul_lt_mul_of_pos_right he hh).not_ge (h'.trans h)

lemma compare_sq (hq : 0 < Q) (hx : 0 ≤ x) (hb : 0 < b) :
    Q*(x-a*(1-|x|))^2 ≤ Q*(b*x)^2 ↔ |x-a*(1-|x|)| ≤ b*x := by
  rw [mul_le_mul_iff_right₀ hq,sq_le_sq,abs_of_nonneg (mul_nonneg hb.le hx)]

lemma reverse_sq (hq : 0 < Q) (hx : 0 ≤ x) (hb : 0 < b) :
    Q*(b*x)^2 ≤ Q*(x-a*(1-|x|))^2 ↔ b*x ≤ |x-a*(1-|x|)| := by
  rw [mul_le_mul_iff_right₀ hq,sq_le_sq,abs_of_nonneg (mul_nonneg hb.le hx)]

lemma bias_positive (hu : Tendsto u atTop (𝓝[>] H.tuned))
    (hx : Tendsto (fun j => bias (u j-H.tuned) (v j)) atTop (𝓝 x)) : 0 ≤ x := by
  refine ge_of_tendsto hx ?_
  filter_upwards [hu.eventually self_mem_nhdsWithin] with j hj
  exact bias_nonneg (sub_nonneg.mpr (le_of_lt hj)) _

lemma bias_error (hx : Tendsto (fun j => bias (u j-H.tuned) (v j)) atTop (𝓝 x)) (a : ℝ) :
    Tendsto (fun j => |bias (u j-H.tuned) (v j)-a*(1-|bias (u j-H.tuned) (v j)|)|)
      atTop (𝓝 |x-a*(1-|x|)|) :=
  (hx.sub ((hx.abs.const_sub 1).const_mul a)).abs

end Tidal.Shooting.Slow.Profile

end ThreeBody.Space
