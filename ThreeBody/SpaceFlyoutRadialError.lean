module

public import ThreeBody.SpaceFlyoutRadialHolder

/-! # Real-variable separation error at every time including a collision -/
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
open Complex (I)

def phaseError (g : Frequency M f) (θ t : ℝ) :=
  ‖g.average t - Complex.exp ((θ:ℂ)*I)‖

namespace Frequency
variable (g : Frequency M f)

/-- An approximate solution of the real Kepler equation. No choice of
logarithm at the contact or continuous unwrapping of an argument is needed. -/
def trial (θ t : ℝ) := g.periodRate*t + θ + g.sine t

lemma phase_distance (θ t : ℝ) :
    ‖g.eccentric t - Complex.exp ((g.trial θ t:ℂ)*I)‖ = phaseError g θ t := by
  have h : Complex.exp ((g.trial θ t:ℂ)*I) * g.rotation t =
      Complex.exp ((θ:ℂ)*I) := by
    rw [rotation,←Complex.exp_add,trial]
    congr 1
    push_cast
    ring
  rw [←mul_one ‖_ - _‖,←g.rotation_norm t,←norm_mul,sub_mul,h]
  rfl

lemma real_error (θ t : ℝ) :
    |g.cosine t - cos (g.trial θ t)| ≤ phaseError g θ t := by
  rw [←g.phase_distance]
  have h := Complex.abs_re_le_norm (g.eccentric t - Complex.exp ((g.trial θ t:ℂ)*I))
  rw [Complex.sub_re,Complex.exp_ofReal_mul_I_re] at h
  simpa [eccentric] using h

lemma imaginary_error (θ t : ℝ) :
    |g.sine t - sin (g.trial θ t)| ≤ phaseError g θ t := by
  rw [←g.phase_distance]
  have h := Complex.abs_im_le_norm (g.eccentric t - Complex.exp ((g.trial θ t:ℂ)*I))
  rw [Complex.sub_im,Complex.exp_ofReal_mul_I_im] at h
  simpa [eccentric] using h

lemma mean_error (θ t : ℝ) :
    |mean (g.trial θ t) - (g.periodRate*t+θ)| ≤ phaseError g θ t := by
  rw [mean,sub_right_comm,show g.trial θ t - (g.periodRate*t+θ) = g.sine t from
    add_sub_cancel_left _ _]
  exact g.imaginary_error θ t

lemma comparison (θ t : ℝ) :
    |g.cosine t - cos (anomaly (g.periodRate*t+θ))|^3 ≤
      4*(phaseError g θ t ^3 + 28 * phaseError g θ t ^2) := by
  have h := cosine_holder (anomaly (g.periodRate*t+θ)) (g.trial θ t)
  rw [mean_anomaly] at h
  have hm := pow_le_pow_left₀ (abs_nonneg _) (g.mean_error θ t) 2
  rw [sq_abs] at hm
  have hh := upper_abs_cube _ _ (pow_le_pow_left₀ (abs_nonneg _) (g.real_error θ t) 3)
    (h.trans (mul_le_mul_of_nonneg_left hm (by norm_num)))
  rw [sub_add_sub_cancel] at hh
  exact hh

lemma distance_comparison (θ t : ℝ) (he : phaseError g θ t ≤ 1) :
    |lengthAt f t - g.axis * profile (g.periodRate*t+θ)|^3 ≤
      116 * g.axis^3 * phaseError g θ t ^2 := by
  have hh := mul_le_mul_of_nonneg_left (g.comparison θ t) (pow_pos g.axis_pos 3).le
  have hm := mul_le_mul_of_nonneg_left he
    (mul_nonneg (pow_pos g.axis_pos 3).le (sq_nonneg (phaseError g θ t)))
  rw [g.radius_formula t,profile,←mul_sub,sub_sub_sub_cancel_left,abs_mul,
    abs_of_pos g.axis_pos,abs_sub_comm,mul_pow]
  linarith only [hh,hm]

end Frequency

end RadialPhase
end Tidal

end ThreeBody.Space
