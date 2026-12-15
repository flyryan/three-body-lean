module

public import ThreeBody.SpaceFlyoutRadialKepler

/-! # Two-point inequalities for the degenerate Kepler equation -/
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
/-- The cubic lower estimate needed at a zero of the Kepler speed. -/
lemma cubic_sine (ha : 0 ≤ a) (hb : a ≤ π) : a^3 ≤ 24*(a-sin a) := by
  let F : ℝ → ℝ := fun w => 24*(w-sin w)-w^3
  have h : ∀ w, HasDerivAt F (24*(1-cos w)-3*w^2) w := by
    intro w
    convert! ((mean_rate w).const_mul 24).sub ((hasDerivAt_id' w).pow 3) using 1
    norm_num
  have hm : MonotoneOn F (Icc 0 π) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun w => 24*(1-cos w)-3*w^2)
      (convex_Icc _ _) (fun w _ => (h w).continuousAt.continuousWithinAt)
      (fun w _ => (h w).hasDerivWithinAt)
    intro w hw
    have hi : w ∈ Icc (0:ℝ) π := interior_subset hw
    have ho := Real.mul_le_sin (show 0 ≤ w/2 by linarith only [hi.1]) (by linarith only [hi.2])
    have hh : w/4 ≤ (2/π)*(w/2) := by
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right pi_lt_four.le hi.1]
    have hl := pow_le_pow_left₀ (show 0 ≤ w/4 by linarith only [hi.1]) (hh.trans ho) 2
    have he := cos_two_mul (w/2)
    rw [mul_div_cancel₀ _ two_ne_zero] at he
    linarith only [he,hl,sin_sq_add_cos_sq (w/2)]
  have hh := hm (left_mem_Icc.mpr pi_pos.le) ⟨ha,hb⟩ ha
  norm_num [F] at hh
  linarith only [hh]

lemma cubic_mean (ha : a ≤ b) (hb : b-a ≤ 4) :
    (b-a)^3 ≤ 96*(mean b-mean a) := by
  have hp : 0 ≤ (b-a)/2 := by linarith only [ha]
  have hh : (b-a)/2 ≤ π := by linarith only [hb,pi_gt_three]
  have hs := mul_le_mul_of_nonneg_left (cos_le_one ((b+a)/2))
    (mul_nonneg two_pos.le (sin_nonneg_of_nonneg_of_le_pi hp hh))
  rw [←sin_sub_sin] at hs
  have hc := cubic_sine hp hh
  unfold mean
  linarith only [hc,hs]

/-- A global two-point inequality. It supplies the additional fractional
power of regularity for separation, beyond the anomaly alone. -/
lemma cosine_square (a b : ℝ) :
    (cos b - cos a)^2 ≤ 2*(b-a)*(mean b-mean a) := by
  let w := (b-a)/2
  let u := (b+a)/2
  have he : mean b - mean a = 2*(w - sin w*cos u) := by
    unfold mean w u
    linarith only [sin_sub_sin b a]
  have hs : sin w ^ 2 ≤ w^2 := sq_le_sq.mpr abs_sin_le_abs
  have hd : b-a = 2*w := by unfold w; ring
  rw [cos_sub_cos,he]
  change (-2*sin u*sin w)^2 ≤ 2*(b-a)*(2*(w-sin w*cos u))
  rw [hd]
  linear_combination 4*hs + 4*sq_nonneg (w-sin w*cos u) + 4*sin w^2*(sin_sq_add_cos_sq u)

end RadialPhase
end Tidal

end ThreeBody.Space
