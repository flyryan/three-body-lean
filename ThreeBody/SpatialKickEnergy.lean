module

public import ThreeBody.SpatialKickTorque

/-! # Reflecting in the kinetic-energy inner product -/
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

def cost (M : Masses) (a b : E) :=
  innerMass M * ‖a‖^2 + outerMass M * ‖b‖^2

def mixed (M : Masses) (V : Triple3) (a b : E) :=
  innerMass M * ⟪a,pair V⟫ + outerMass M * ⟪b,Flyout.offset M V⟫

lemma cost_positive (M : Masses) (ha : a ≠ 0) (b : E) : 0 < cost M a b :=
  add_pos_of_pos_of_nonneg
    (mul_pos (inner_pos M) (pow_pos (norm_pos_iff.mpr ha) _))
    (mul_nonneg (outer_pos M).le (sq_nonneg _))

lemma mixed_shift (M : Masses) (V : Triple3) (a b y : E) (r : ℝ) :
    mixed M V a (b+r • y) =
    mixed M V a b + r*(outerMass M * ⟪y,Flyout.offset M V⟫) := by
  rw [mixed,mixed,inner_add_left,real_inner_smul_left]
  ring

lemma quadratic (M : Masses) (V : Triple3) (a b : E) (t : ℝ) :
    M.spread (shift M V (t • a) (t • b)) =
      M.spread V + t*(2*mixed M V a b+t*cost M a b) := by
  rw [Flyout.kinetic_identity,Flyout.kinetic_identity,shift_pair,shift_outer]
  simp only [cost,mixed,norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_smul_right,real_inner_comm a (pair V),real_inner_comm b (Flyout.offset M V)]
  ring

/-- Reflect the velocity in the kinetic-energy inner product. -/
def factor (M : Masses) (V : Triple3) (a b : E) :=
  -(2*mixed M V a b)/cost M a b

def mirror (M : Masses) (V : Triple3) (a b : E) :=
  shift M V (factor M V a b • a) (factor M V a b • b)

lemma mirror_spread (M : Masses) (V : Triple3) (ha : a ≠ 0) (b : E) :
    M.spread (mirror M V a b) = M.spread V := by
  rw [mirror,quadratic,factor,div_mul_cancel₀ _ (cost_positive M ha b).ne',
    add_neg_cancel,mul_zero,add_zero]

end Tidal.Retune

end ThreeBody.Space
