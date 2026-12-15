module

public import ThreeBody.SpatialShearMirrors

/-! # The initial expansion rate, energy and inner angular momentum -/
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


lemma dot (Z : Triple3) :
    mass.relative lineUp Z = (1/2:ℝ)*⟪base,pair Z⟫ + 684*⟪base,Flyout.offset mass Z⟫ := by
  unfold Masses.relative Flyout.offset pair lineUp
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  norm_num [mass,Masses.total,Flyout.right]
  ring

lemma dilation (p s : ℝ) : mass.relative lineUp (initial p s) = 684*p := by
  rw [dot,initial_pair,initial_outer,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,base_norm]
  ring

lemma binding_value : mass.binding lineUp = 1+2/2053+2/2051 := by
  have h₁ : ‖lineUp.2.1-lineUp.1‖ = 2053/2 := by
    rw [lineUp,←sub_smul,norm_smul,base_norm,Real.norm_eq_abs]; norm_num
  have h₂ : ‖lineUp.2.2-lineUp.1‖ = 2051/2 := by
    rw [lineUp,←sub_smul,norm_smul,base_norm,Real.norm_eq_abs]; norm_num
  have h₃ : ‖lineUp.2.2-lineUp.2.1‖ = 1 := by change ‖pair lineUp‖ = _;rw [vector_pair,base_norm]
  rw [Masses.binding,h₁,h₂,h₃]
  norm_num [mass]

lemma energy (p s : ℝ) : mass.energyOf lineUp (initial p s) =
    p^2/3 - (1+2/2053+2/2051) := by
  rw [(preserved p s).energy,Masses.energyOf,Flyout.kinetic_identity,coast_outer,
    coast_pair,norm_zero,norm_smul,base_norm,Shooting.Tilt.weight,
    Real.norm_eq_abs,mul_one,sq_abs,binding_value]
  ring

lemma moment_one : ‖moment base normal‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [moment_norm,dot_zero,base_norm,normal_norm]; norm_num

lemma first_spin (p s : ℝ) :
    ‖spin lineUp (initial p s)‖ = |transverse p s| := by
  rw [spin,vector_pair,initial_pair,correction,area_right,ray,moment_add,
    area_right,moment_self,smul_zero,zero_add,norm_smul,moment_one,mul_one,Real.norm_eq_abs]

lemma transverse_zero (hp : 1 ≤ p) (s : ℝ) :
    transverse p s = 0 ↔ s = 0 := by
  have h : 0 < p := zero_lt_one.trans_le hp
  rw [transverse,div_eq_zero_iff]
  simp [h.ne',show 1+s^2 ≠ 0 by positivity]

end Example

end Tidal.Shear

end ThreeBody.Space
