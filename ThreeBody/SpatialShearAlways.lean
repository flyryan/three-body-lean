module

public import ThreeBody.SpatialShearAvoidance
public import ThreeBody.SpatialShearVisits

/-! # A lower bound on the inner energy at all times -/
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

variable (H : MaximalFlight mass lineUp V D f) (h : Profile p s V)
include H h


lemma energy_floor (hs : s ≠ 0) (ht : 0 ≤ t) :
    -3 ≤ specific mass (f t) (deriv f t) := by
  obtain ⟨v,hv,hT⟩ := leaves H h
  let g : Leg mass f := ⟨_,_,_,_,_,H.flight,hT⟩
  have hw : |RadialPhase.instant mass g.e f t-RadialPhase.instant mass g.e f 0| ≤
      2*(mass.G*mass.m₁)*3/(2*v*1024^2) :=
    (controls H hT).work ht (fun _ hu => (separation_bounds H h hs hu.1).1)
  have ho : Sundman.ordinary (f 0) := by rw [H.position]; exact ordinary
  rw [RadialPhase.instant_eq (g.physical ht) (separation_bounds H h hs ht).1,
    RadialPhase.instant_eq (g.physical le_rfl) ho,H.position,H.velocity.deriv] at hw
  have h₀ : -2 ≤ specific mass lineUp V := by
    rw [specific,vector_pair,base_norm,show gm mass = 2 by norm_num [gm,mass]]
    linarith only [sq_nonneg ‖pair V‖]
  have hv' : 0 < v := by linarith
  have hh : 2*(mass.G*mass.m₁)*3/(2*v*1024^2) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    norm_num [mass]
    linarith
  linarith only [h₀,(abs_le.mp (hw.trans hh)).1]

lemma tide (ht : 0 ≤ t) : ‖Bounds.field mass (f t)‖ ≤ 1/8 := by
  obtain ⟨v,_,hT⟩ := leaves H h
  have hc : 1024 ≤ clearance mass 2 f t := (controls H hT).lower ht
  have ha := force_size mass (by norm_num : (0:ℝ)<1024) (hc.trans (hT.clear ht))
  apply ha.trans
  have hr : ‖pair (f t)‖ < 2 := hT.short t ht
  change 2*(1*1)*‖pair (f t)‖/(1024:ℝ)^3 ≤ _
  linarith only [hr]

lemma dilation_bound (ht : 0 ≤ t) : |Detection.dilation f t| ≤ 3 := by
  obtain ⟨v,_,hT⟩ := leaves H h
  exact (abs_real_inner_le_norm _ _).trans ((controls H hT).speeds ht).2

lemma momentum_upper (ht : 0 ≤ t) : ‖BoundedPair.turn f t‖ ≤ (10001/10000)*|s| := by
  have hn := norm_sub_norm_le (BoundedPair.turn f t) (spin lineUp V)
  rw [h.spin_size] at hn
  linarith only [hn,spin_accuracy H h ht]

end Example

end Tidal.Shear

end ThreeBody.Space
