module

public import Ephem.Arc

@[expose] public section
noncomputable section
namespace Ephem

open Set Filter Real
open scoped Topology RealInnerProductSpace
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Tidal.Passage
open ThreeBody.Space.Tidal.Scattering ThreeBody.Space.Burrau
open ThreeBody.Release
variable {M : Masses} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {D : Set ℝ} {X Y:ℝ→E} {x y W:E}
  {a b c d e k s t T R u v l h S r : ℝ}
variable {B:Bounds M} {U A H p q m n w j ρ τ σ γ : ℝ}
open Flyout (left right left_pos right_pos)

/- Each Jacobi offset costs the square of its own mass share.
This keeps the result uniform even for unbalanced masses. -/
lemma share (g:B.Zone P) (ha:|a|≤B.w) :
    ‖remValue M P a‖ ≤ a^2*B.L^2/B.gap P^3 ∧
    ‖remForce M P a‖ ≤ 3*(a^2*B.L^2)/B.gap P^4:=by
  have r:=arc_bound g ha
  have w:‖a • pair P‖^2 ≤ a^2*B.L^2:=by
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) g.small 2) (sq_nonneg _)
  refine ⟨(defect_bound g.outer ((le_add_of_nonneg_right (norm_nonneg _)).trans r)
    (arc_lower g ha)).trans ?_, (Newton.Transport.near_remainder g.outer r).trans ?_⟩
  · exact div_le_div_of_nonneg_right w (pow_nonneg g.outer.le 3)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left w (by norm_num)) (pow_nonneg g.outer.le 4)

lemma collect {i₀:ℝ} (hi:0 < i₀) (hj:0<j) (he:i₀+j=1)
    (hu:u ≤ (-j)^2*A) (hv:v ≤ i₀^2*A) : u/j + v/i₀ ≤ A :=by
  have x:u/j ≤ j*A:=by rw [div_le_iff₀ hj];linarith only [hu]
  have y:v/i₀ ≤ i₀*A:=by rw [div_le_iff₀ hi];linarith only [hv]
  linarith only [x,y,congrArg (·*A) he]

lemma potential_le (g:B.Zone P) : |potential M P| ≤ B.L^2/B.gap P^3:=by
  have h:=right_pos M
  have k:=left_pos M
  rw [potential]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_div,abs_of_pos h,abs_of_pos k,←Real.norm_eq_abs,←Real.norm_eq_abs]
  apply collect k h (Flyout.split M)
  · rw [←mul_div_assoc];exact (share g (mass_left B)).1
  · rw [←mul_div_assoc];exact (share g (mass_right B)).1

lemma recoil_le (g:B.Zone P) : ‖recoil M P‖ ≤ 3*B.L^2/B.gap P^4:=by
  have h:=right_pos M
  have k:=left_pos M
  rw [recoil]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr h.le),
    Real.norm_of_nonneg (inv_nonneg.mpr k.le),inv_mul_eq_div,inv_mul_eq_div]
  apply collect k h (Flyout.split M)
  · exact (share g (mass_left B)).2.trans (by apply le_of_eq; ring)
  · exact (share g (mass_right B)).2.trans (by apply le_of_eq; ring)

end Ephem
