module

public import ThreeBody.SpatialShearPoles

/-! # An explicit modulus for all three physical velocities -/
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
  {p q t s r T e v L a b c d j k S A B R σ : ℝ}

namespace Example
open Shooting.Tilt (mass base normal base_norm normal_norm weight gravity)
open Retune (Same shift shift_pair shift_outer)


lemma ray_inner (s t : ℝ) : ⟪ray s,ray t⟫ = 1+s*t := by
  unfold ray
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    dot_zero, real_inner_comm base normal, dot_zero, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, base_norm, normal_norm]
  ring

lemma chord (p s t : ℝ) :
    ‖correction p s - correction p t‖^2 =
      (width p * (s-t))^2/((1+s^2)*(1+t^2)) := by
  rw [correction,correction,norm_sub_sq_real,norm_smul,norm_smul,
    mul_pow,mul_pow,ray_length,ray_length,Real.norm_eq_abs,Real.norm_eq_abs,
    sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right,ray_inner]
  unfold transverse width
  field_simp
  ring

lemma chord_le (hp : 1 ≤ p) (hq : p ≤ 2) (s t : ℝ) :
    ‖correction p s - correction p t‖ ≤ |s-t| := by
  have h : (width p)^2 ≤ 1 := by
    have hh : width p ≤ 1 := by unfold width; linarith
    nlinarith [width_pos hp]
  have hu : 1 ≤ (1+s^2)*(1+t^2) :=
    one_le_mul_of_one_le_of_one_le (by nlinarith) (by nlinarith)
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [chord,sq_abs,mul_pow]
  exact (div_le_self (by positivity) hu).trans
    (mul_le_of_le_one_left (sq_nonneg _) h)

end Example

end Tidal.Shear

end ThreeBody.Space
