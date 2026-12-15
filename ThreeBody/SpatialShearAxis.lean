module

public import ThreeBody.SpatialShearTides

/-! # Speed of the line of sight, including at inner contacts -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shear
open Burrau
open Flyout (innerMass outerMass inner_pos outer_pos)
open Shooting.Inclined (total angular_vector)
open BoundedPair (Tail Trial Outcome turn lengthAt clearance)
open Ejection (jacobi separation radialSpeed)
open Detection (innerRadius rho)
open RadialPhase (Leg lenz reaction response)
open LongRange (Contacts RepeatTest moment_scale moment_add moment_self)
open Average (area_right)
open Beyond (combined ratio outer)
variable {M : Masses} {Q V P Z : Triple3} {X Y : ℝ → E}
  {x y z u w K N : E} {D : Set ℝ} {f : ℝ → Triple3}
  {p q t s r T e v L a b c d j k h S A B R σ : ℝ}

lemma sight_norm (hy : 0 < ‖y‖) : ‖unitEdge y‖ = 1 := by
  rw [unitEdge,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hy).le,inv_mul_cancel₀ hy.ne']

lemma rescale (x : E) (hy : 0 < ‖y‖) :
    ‖moment x y‖ = ‖y‖*‖moment x (unitEdge y)‖ := by
  rw [unitEdge,area_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hy).le,
    mul_inv_cancel_left₀ hy.ne']

def directionRate (y w : E) := ‖y‖⁻¹ • w - (⟪y,w⟫/‖y‖^3) • y

lemma direction_rate (hy : 0 < ‖Y t‖) (h : HasDerivAt Y w t) :
    HasDerivAt (fun s => unitEdge (Y s)) (directionRate (Y t) w) t := by
  have ht := ((Newton.Transport.length_deriv h hy).inv hy.ne').smul h
  have he : -(⟪Y t,w⟫/‖Y t‖)/‖Y t‖^2 = -(⟪Y t,w⟫/‖Y t‖^3) := by field_simp
  convert! ht using 1
  rw [directionRate,he]
  module

lemma direction_norm (hy : 0 < ‖y‖) (w : E) :
    ‖directionRate y w‖ = ‖moment y w‖ / ‖y‖^2 := by
  apply (pow_left_inj₀ (norm_nonneg _) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  rw [directionRate,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm y w,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_pow,sq_abs,mul_pow,sq_abs,div_pow (‖moment y w‖),moment_norm]
  field_simp
  ring

lemma torque_size (M : Masses) (hd : 0 < d) (hs : d ≤ separation P)
    (hy : 0 < ‖Flyout.offset M P‖) (hu : ‖Flyout.offset M P‖ ≤ 2*d)
    (hm : ‖moment (pair P) (unitEdge (Flyout.offset M P))‖ ≤ b) :
    ‖moment (pair P) (Bounds.field M P)‖ ≤
      (6*(M.G*M.m₁)*b/d^3)*‖pair P‖ := by
  obtain ⟨ha,hc⟩ := le_min_iff.mp hs
  have h := mul_pos M.grav M.h₁
  have hl := inverse_cube hd ha hc
  have hn := abs_norm_sub_norm_le (P.2.1-P.1) (P.2.2-P.1)
  rw [sub_sub_sub_cancel_right,norm_sub_rev P.2.1 P.2.2] at hn
  rw [torque_formula,norm_smul,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos h,rescale _ hy]
  have hq := mul_le_mul hu hm (norm_nonneg _) (by positivity)
  have ht : |(‖P.2.1-P.1‖^3)⁻¹-(‖P.2.2-P.1‖^3)⁻¹| ≤ 3*‖P.2.2-P.2.1‖/d^4 :=
    hl.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num))
      (by positivity))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left ht h.le) hq
    (by positivity) (by positivity)).trans_eq ?_
  unfold pair
  field_simp
  ring

end Tidal.Shear

end ThreeBody.Space
