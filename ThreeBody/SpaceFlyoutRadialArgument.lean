module

public import ThreeBody.SpaceFlyoutRadialClock

/-! # An ordinary argument chart at the limiting phase -/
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
/-- A fixed chart near the limiting phase, with no cut traversed at impact. -/
def offsetAngle (z : ℂ) := arctan (z.im / z.re)
def offsetRate (z u : ℂ) :=
  1 / (1+(z.im/z.re)^2) * ((u.im*z.re - z.im*u.re)/z.re^2)

lemma offset_eq {z : ℂ} (h : 0 < z.re) : offsetAngle z = z.arg := by
  have hh := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h))
  rw [offsetAngle,←Complex.tan_arg,Real.arctan_tan hh.1 hh.2]

lemma offset_deriv {p : ℝ → ℂ} {u : ℂ} (h : 0 < (p t).re) (d : HasDerivAt p u t) :
    HasDerivAt (fun s => offsetAngle (p s)) (offsetRate (p t) u) t :=
  ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t d).div
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t d) h.ne').arctan

lemma offset_small {z : ℂ} (h : 1/2 ≤ z.re) :
    |offsetAngle z| ≤ 2*‖z-1‖ := by
  have hp : 0 < z.re := lt_of_lt_of_le (by norm_num) h
  have hi := Complex.abs_im_le_norm (z-1)
  rw [Complex.sub_im,Complex.one_im,sub_zero] at hi
  unfold offsetAngle
  apply Real.abs_arctan_le_abs.trans
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  linarith only [hi,mul_le_mul_of_nonneg_left h (norm_nonneg (z-1))]

lemma offset_slow {z : ℂ} (u : ℂ) (h : 1/2 ≤ z.re) (hh : ‖z‖ ≤ 2) :
    |offsetRate z u| ≤ 16*‖u‖ := by
  have hr : |z.re| ≤ 2 := (Complex.abs_re_le_norm _).trans hh
  have hi : |z.im| ≤ 2 := (Complex.abs_im_le_norm _).trans hh
  have hq : 1/4 ≤ z.re^2 := by
    linarith only [pow_le_pow_left₀ (show (0:ℝ) ≤ 1/2 by norm_num) h 2]
  have hd : 0 < z.re^2 := lt_of_lt_of_le (by norm_num) hq
  have hz : 0 < 1+(z.im/z.re)^2 := by positivity
  rw [offsetRate,abs_mul,abs_of_pos (div_pos one_pos hz)]
  refine (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hz).mpr ?_)).trans ?_
  · exact le_add_of_nonneg_right (sq_nonneg _)
  rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul (Complex.abs_im_le_norm u) hr (abs_nonneg _) (norm_nonneg _),
    mul_le_mul hi (Complex.abs_re_le_norm u) (abs_nonneg _) two_pos.le,
    mul_le_mul_of_nonneg_left hq (norm_nonneg u)]

end RadialPhase
end Tidal

end ThreeBody.Space
