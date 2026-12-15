module

public import ThreeBody.SpatialShearPositions

/-! # An explicit curve of velocities conserving energy and both momenta -/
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


lemma dot_zero : ⟪base,normal⟫ = 0 := by simp [dot3,base,normal]

lemma ray_dot (s : ℝ) : ⟪ray s,base⟫ = s := by
  rw [ray,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    base_norm,real_inner_comm base normal,dot_zero]
  ring

lemma ray_length (s : ℝ) : ‖ray s‖^2 = 1+s^2 := by
  rw [ray,norm_add_sq_real,norm_smul,base_norm,normal_norm,real_inner_smul_left,
    dot_zero,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

lemma ray_nonzero (s : ℝ) : ray s ≠ 0 := by
  intro hh
  have he := ray_length s
  rw [hh,norm_zero] at he
  nlinarith

lemma smallMass : innerMass mass = 1/2 := by norm_num [innerMass,mass]

lemma fraction (p s : ℝ) :
    Retune.factor mass (coast p) (ray s) ((-(1/1368):ℝ) • ray s) = transverse p s := by
  rw [Retune.factor,Retune.mixed,Retune.cost,coast_outer,coast_pair,inner_zero_right,
    real_inner_smul_left,real_inner_smul_right,ray_dot,smallMass,Shooting.Tilt.weight,norm_smul,
    mul_pow,Real.norm_eq_abs,sq_abs,ray_length,transverse]
  have h : 0 < 1+s^2 := by positivity
  field_simp
  ring

lemma reflection (p s : ℝ) : initial p s =
    Retune.mirror mass (coast p) (ray s) ((-(1/1368):ℝ) • ray s) := by
  rw [Retune.mirror,fraction,initial,correction,smul_comm (transverse p s)]

lemma preserved (p s : ℝ) : Same mass lineUp (coast p) (initial p s) := by
  rw [reflection]
  apply Retune.mirror_same _ (ray_nonzero _)
  rw [Retune.torque,vector_pair,vector_outer,smallMass,Shooting.Tilt.weight,moment_scale,area_right]
  module

lemma total_zero (p s : ℝ) : total mass lineUp (initial p s) = 0 := by
  rw [(preserved p s).rotation,total,spin,(coast_repeats p).1,vector_outer,coast_outer,
    moment_scale,area_right,moment_self]
  simp

end Example

end Tidal.Shear

end ThreeBody.Space
