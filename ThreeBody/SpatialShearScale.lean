module

public import ThreeBody.SpatialShearDeparture

/-! # The initial misalignment is no larger than the small transverse velocity -/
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


lemma total (h : Profile p s V) : combined mass f 0 = 0 := by
  rw [combined,outer,(show deriv (jacobi mass f) 0 = Flyout.offset mass V from
    (Flyout.offset_deriv mass H.velocity).deriv),jacobi,BoundedPair.turn,H.position,H.velocity.deriv]
  have he := h.zero
  rw [Shooting.Inclined.total,smallMass,Shooting.Tilt.weight] at he
  rw [show ratio mass = 3/4 by norm_num [ratio,Flyout.left,Flyout.right,mass,Masses.total]]
  have ha := congrArg (fun x : E => (3/2:ℝ) • x) he
  simp only [smul_add,smul_smul,smul_zero] at ha
  rw [add_comm]
  norm_num at ha
  exact ha

lemma first_pole : sight mass f 0 = base := by
  rw [sight,jacobi,H.position,vector_outer,unitEdge,norm_smul,base_norm,smul_smul]
  norm_num

lemma scale_zero (h : Profile p s V) :
    size mass 1 f 0 = |s| := by
  have hj : ‖BoundedPair.turn f 0‖ = |s| := by
    rw [BoundedPair.turn,H.position,H.velocity.deriv,h.spin_size]
  have hw : ‖errorVec mass 1 f 0‖ ≤ |s| := by
    have hc : Sundman.ordinary (f 0) := by rw [H.position]; exact ordinary
    have hr := RadialPhase.vector_ray (gm_pos mass) (pair lineUp) (pair V)
    rw [show unitEdge (pair lineUp) = base by rw [vector_pair,unitEdge,base_norm,inv_one,one_smul],
      show ‖moment (pair lineUp) (pair V)‖ = _ from h.spin_size,
      show gm mass = 2 by norm_num [gm,mass]] at hr
    rw [errorVec,one_smul,first_pole H,RadialPhase.lenz_regular mass hc,H.position,H.velocity.deriv,
      show gm mass = 2 by norm_num [gm,mass],hr]
    linarith only [mul_le_mul_of_nonneg_right h.norm_le (abs_nonneg (s))]
  rw [size,total H h,norm_zero,hj,max_eq_left hw,max_eq_right (abs_nonneg _)]

end Example

end Tidal.Shear

end ThreeBody.Space
