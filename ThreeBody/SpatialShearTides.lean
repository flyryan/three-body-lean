module

public import ThreeBody.SpatialKickRelease
public import ThreeBody.SpatialBeyondConserved

/-! # A tidal torque bound retaining the angle between the two Jacobi vectors -/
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

lemma inverse_cube (hd : 0 < d) (ha : d ≤ a) (hb : d ≤ b) :
    |(a^3)⁻¹-(b^3)⁻¹| ≤ 3 * |a-b| / d^4 := by
  have hp := hd.trans_le ha
  have hq := hd.trans_le hb
  have he : (a^3)⁻¹-(b^3)⁻¹ =
      (b-a)*(1/(a^3*b)+1/(a^2*b^2)+1/(a*b^3)) := by
    field_simp
    ring
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/(a^3*b)+1/(a^2*b^2)+1/(a*b^3)),
    abs_sub_comm]
  have aux (x : ℝ) (hx : d^4 ≤ x) : 1/x ≤ 1/d^4 := by
    exact one_div_le_one_div_of_le (by positivity) hx
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (aux (a^3*b) ?_) (aux (a^2*b^2) ?_)) (aux (a*b^3) ?_)) (abs_nonneg _)).trans_eq ?_
  · rw [show d^4 = d^3*d by ring]
    gcongr
  · rw [show d^4 = d^2*d^2 by ring]
    gcongr
  · rw [show d^4 = d*d^3 by ring]
    gcongr
  ring

lemma force_size (M : Masses) (hd : 0 < d) (hs : d ≤ separation P) :
    ‖Bounds.field M P‖ ≤ 2*(M.G*M.m₁)*‖pair P‖/d^3 := by
  have h := mul_pos M.grav M.h₁
  obtain ⟨ha,hc⟩ := le_min_iff.mp hs
  have hl := Newton.pull_lip hd hc ha
  rw [sub_sub_sub_cancel_right,norm_sub_rev (pull _)] at hl
  rw [Bounds.field,norm_smul,Real.norm_of_nonneg h.le]
  exact (mul_le_mul_of_nonneg_left hl h.le).trans_eq (by unfold pair; ring)

lemma torque_formula (M : Masses) (P : Triple3) :
    moment (pair P) (Bounds.field M P) =
      (-(M.G*M.m₁)*((‖P.2.1-P.1‖^3)⁻¹-(‖P.2.2-P.1‖^3)⁻¹)) •
        moment (pair P) (Flyout.offset M P) := by
  have ha := Average.pull_moment (P.2.1-P.1) (P.2.2-P.1)
  rw [sub_sub_sub_cancel_right] at ha
  have hb := LongRange.arm_moment M P 1
  simp only [LongRange.armB,inv_one,one_smul] at hb
  rw [Bounds.field,area_right]
  rw [←show pair P = P.2.2-P.2.1 from rfl] at ha
  rw [show moment (pair P) (pull (P.2.1-P.1)-pull (P.2.2-P.1)) = _ from ha,hb]
  module

end Tidal.Shear

end ThreeBody.Space
