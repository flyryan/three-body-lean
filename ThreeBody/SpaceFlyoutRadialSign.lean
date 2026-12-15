module

public import ThreeBody.SpaceFlyoutRadialOffset

/-! # The regular phase detects all reversals of the inner radius -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace RadialPhase
open BoundedPair (Tail Outcome lengthAt clearance)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
/-- The imaginary part after subtracting the sine correction. -/
def indicator (c s : ℝ) := s*cos s - c*sin s

lemma indicator_pos (hs : 0 < s) (hu : s^2 < 2) (hc : c < 1-s^2/2) :
    0 < indicator c s := by
  have h : 0 < cos s := lt_of_lt_of_le (by linarith only [hu]) one_sub_sq_div_two_le_cos
  have hh : s < π := by
    have hh : s < 2 := by nlinarith only [hu]
    linarith only [hh,pi_gt_three]
  have hi := sin_pos_of_pos_of_lt_pi hs hh
  unfold indicator
  apply sub_pos.mpr
  exact (mul_lt_mul_of_pos_right (hc.trans_le one_sub_sq_div_two_le_cos) hi).trans_le
    (by rw [mul_comm s]; exact mul_le_mul_of_nonneg_left (sin_le hs.le) h.le)

lemma indicator_aligned (hu : s^2 < 2) (hc : s ≠ 0 → c < 1-s^2/2) :
    ∃ u : ℝ, 0 < u ∧ indicator c s = u*s := by
  rcases lt_trichotomy s 0 with h|h|h
  · have hi := indicator_pos (c:=c) (neg_pos.mpr h) (by rwa [neg_sq])
      (by rw [neg_sq]; exact hc h.ne)
    have he : indicator c (-s) = -indicator c s := by
      rw [indicator,indicator,cos_neg,sin_neg]
      ring
    rw [he] at hi
    exact ⟨_,div_pos_of_neg_of_neg (neg_pos.mp hi) h,(div_mul_cancel₀ _ h.ne).symm⟩
  · exact ⟨1,one_pos,by simp [h,indicator]⟩
  exact ⟨_,div_pos (indicator_pos h hu (hc h.ne')) h,(div_mul_cancel₀ _ h.ne').symm⟩

namespace Frequency
variable (g : Frequency M f)

lemma angular_gap (ht : g.T ≤ t) (hi : instant M g.e f t < 0) (hs : g.sine t ≠ 0) :
    g.cosine t < 1-g.sine t^2/2 := by
  have hp : 0 < ‖pair (f t)‖ := by
    by_contra! hh
    have h : lengthAt f t = 0 := le_antisymm hh (norm_nonneg _)
    exact hs (by rw [sine,pairing_zero h,mul_zero])
  rw [instant_eq (g.physical ht) (Ejection.outside_regular (g.separation_pos ht) hp),
    specific,sub_neg,div_lt_div_iff₀ two_pos hp] at hi
  have hm := sq_nonneg ‖moment (pair (f t)) (pair (deriv f t))‖
  rw [moment_norm] at hm
  have hd : pairing f t^2 < 2 * gm M * ‖pair (f t)‖ := by
    unfold pairing
    linarith only [hm,mul_lt_mul_of_pos_left hi hp]
  have hk := gm_pos M
  have hl := g.positive
  rw [cosine,sine,show lengthAt f t = ‖pair (f t)‖ from rfl,sub_lt_sub_iff_left]
  field_simp
  linarith only [hd]

end Frequency

end RadialPhase
end Tidal

end ThreeBody.Space
