module

public import ThreeBody.SpatialKickGeometry

/-! # A shear that preserves the total angular momentum -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Retune
open Burrau
open Flyout (innerMass outerMass inner_pos outer_pos)
open Shooting.Inclined (total angular_vector)
open BoundedPair (Trial Outcome)
open LongRange (Contacts RepeatTest moment_scale moment_add moment_self)
open Average (area_right)
variable {M : Masses} {Q V P Z : Triple3} {x y u v w z a b d c : E}
  {p q t s r ε α β : ℝ} {D : Set ℝ} {f : ℝ → Triple3}

/-- Even for collinear positions a change with zero torque can impart
nonzero angular momentum to the pair. -/
theorem available (M : Masses) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ a b, torque M x y a b = 0 ∧ moment x a ≠ 0 := by
  have ho := (outer_pos M).ne'
  by_cases he : moment x y = 0
  · obtain ⟨r,hr,hr'⟩ := along hx hy he
    obtain ⟨a,ha⟩ := sideways hx
    refine ⟨a,(-innerMass M/(outerMass M*r)) • a,?_,ha⟩
    rw [torque,hr',moment_scale,area_right,smul_smul,smul_smul,←add_smul]
    rw [show innerMass M + outerMass M * r * (-innerMass M/(outerMass M*r)) = 0 by
      rw [mul_div_cancel₀ _ (mul_ne_zero ho hr),add_neg_cancel],zero_smul]
  refine ⟨y,(innerMass M/outerMass M) • x,?_,he⟩
  rw [torque,area_right,reverse x y,smul_smul,mul_div_cancel₀ _ ho,smul_neg,add_neg_cancel]

lemma torque_shift (M : Masses) (x y a b : E) (t : ℝ) :
    torque M x y a (b+t • y) = torque M x y a b := by
  rw [torque,torque,moment_add,area_right,moment_self,smul_zero,add_zero]

lemma torque_scale (M : Masses) (x y a b : E) (t : ℝ) :
    torque M x y (t • a) (t • b) = t • torque M x y a b := by
  rw [torque,torque,area_right,area_right,smul_add]
  module

lemma total_shift (M : Masses) (Q V : Triple3) (a b : E) :
    total M Q (shift M V a b) =
      total M Q V + torque M (pair Q) (Flyout.offset M Q) a b := by
  rw [total,spin,shift_pair,shift_outer,moment_add,moment_add,smul_add,smul_add,total,spin,torque]
  abel

end Tidal.Retune

end ThreeBody.Space
