module

public import ThreeBody.SpatialShearRange

/-! # An initial-data test that does not require specifying the direction of the perturbation -/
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


def outward (Z : Triple3) := ⟪base,Flyout.offset mass Z⟫

/-- This compares an arbitrary launch with the radial launch at
reference speed p. Only the absolute value of u is used. -/
structure Profile (p u : ℝ) (V : Triple3) : Prop where
  energy : mass.energyOf lineUp V = p^2/3-(1+2/2053+2/2051)
  zero : Shooting.Inclined.total mass lineUp V = 0
  spin_size : ‖spin lineUp V‖ = |u|
  norm_le : ‖pair V‖ ≤ 2
  bound : |u| ≤ 1/500
  positive : 0 < outward V
  minimum : 99/100 ≤ outward V^2
  square : p^2 ≤ outward V^2+1/100

lemma outward_eq (p s : ℝ) : outward (initial p s) = speed p s := by
  rw [outward,initial_outer,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,base_norm,correction,
    real_inner_smul_right,real_inner_comm (ray s) base,ray_dot,speed]
  ring

lemma Window.profile (h : Window p s) : Profile p (transverse p s) (initial p s) := by
  exact ⟨energy p s,total_zero p s,first_spin p s,by rw [initial_pair];exact h.norm_le,
    h.bound,by rw [outward_eq];exact h.positive,by rw [outward_eq];exact h.minimum,
    by rw [outward_eq];exact h.square⟩

end Example

end Tidal.Shear

end ThreeBody.Space
