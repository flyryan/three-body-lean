module

public import ThreeBody.SpatialShearProfile

/-! # Every velocity in the window produces a bounded-pair escape -/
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

variable (H : MaximalFlight mass lineUp V D f)
include H


lemma radius : rho mass f 0 = 1026 := by
  rw [rho,H.position,vector_outer,norm_smul,base_norm,Real.norm_eq_abs]
  norm_num

lemma initial_speed : radialSpeed mass f 0 = outward V := by
  have hh : deriv (jacobi mass f) 0 = Flyout.offset mass V :=
    (Flyout.offset_deriv mass H.velocity).deriv
  rw [radialSpeed,hh,jacobi,H.position,Early.outward,vector_outer,
    real_inner_smul_left,norm_smul,base_norm,Real.norm_of_nonneg (by norm_num),outward]
  ring

lemma departs (h : Profile p s V) :
    BoundedPair.Opening mass (mass.energyOf lineUp V) 2 f 0 := by
  have hi : clearance mass 2 f 0 = 1024 := by rw [clearance,radius H]; norm_num
  refine ⟨?_,⟨?_,?_,?_⟩,?_⟩
  · rw [innerRadius,H.position,vector_pair,base_norm]
    norm_num
  · rw [hi]; norm_num
  · rw [initial_speed H]; exact h.positive
  · rw [Shooting.Tilt.gravity,hi,initial_speed H]
    linarith only [h.minimum]
  rw [Shooting.Tilt.weight,Ejection.reserve,Shooting.Tilt.gravity,hi,initial_speed H,h.energy]
  have hb : BoundedPair.binding mass = 1 := by norm_num [BoundedPair.binding,mass]
  rw [hb]
  linarith only [h.square]

lemma leaves (h : Profile p s V) :
    ∃ v, 1/2 ≤ v ∧ Tail mass (mass.energyOf lineUp V) 2 D f 0 v := by
  obtain ⟨u,hu,ht⟩ := (departs H h).departure (Ejection.journey H) H.flight.origin
  rw [Ejection.reserve,Shooting.Tilt.gravity,clearance,radius H,initial_speed H] at hu
  exact ⟨u,le_of_sq_le_sq (by linarith only [hu,h.minimum]) ht.pace.le,ht⟩

end Example

end Tidal.Shear

end ThreeBody.Space
