module

public import ThreeBody.SpatialShearFactors

/-! # A positive distance from every future collision for every nonzero parameter -/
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


lemma controls (ht : Tail mass (mass.energyOf lineUp V) 2 D f 0 v) :
    Data (⟨_,_,_,_,_,H.flight,ht⟩ : Leg mass f) 1 1024 4 3 := by
  let g : Leg mass f := ⟨_,_,_,_,_,H.flight,ht⟩
  have hc : 1024 ≤ clearance mass 2 f 0 := by rw [clearance,radius H];norm_num
  refine ⟨show Sundman.ordinary (f 0) by rw [H.position];exact ordinary,
    by norm_num,by change (2:ℝ) ≤ 1024;norm_num,hc,?_,by change (2:ℝ)*4 ≤ 3^2;norm_num,
    by norm_num⟩
  have hb : outerMass mass * Detection.gravity mass / 1024 ≤ BoundedPair.binding mass / 2 :=
    by norm_num [Shooting.Tilt.weight,Shooting.Tilt.gravity,BoundedPair.binding,mass,
      outerMass,Masses.total,Detection.gravity]
  have hr := sharp g (by norm_num : (0:ℝ) < 1024) hc hb
  rwa [show 2*gm mass = 4 by norm_num [gm,mass]] at hr

/-- One vector estimate holds for every time, without excluding passages. -/
theorem spin_accuracy (h : Profile p s V) (ht : 0 ≤ t) :
    ‖BoundedPair.turn f t-spin lineUp V‖ ≤ |s|/10000 := by
  obtain ⟨v,hv,hT⟩ := leaves H h
  have hc := controls H hT
  have hx : gain mass 2 v 3 1024 < 1 := (smallGain hv).trans_lt (by norm_num)
  have hu : ‖BoundedPair.turn f t-BoundedPair.turn f 0‖ ≤
      spinFactor mass 2 v 3 1024*(size mass 1 f 0/(1-gain mass 2 v 3 1024)) :=
    hc.variation hx ht
  rw [scale_zero H h,show BoundedPair.turn f 0 = spin lineUp V by
    rw [BoundedPair.turn,H.position,H.velocity.deriv]] at hu
  exact hu.trans (by linarith only [margin hv (abs_nonneg (s))])

/-- A strict positive gap proportional to the square of the initial spin.
The other distances are at least 1024, and the inner distance stays below two. -/
theorem separation_bounds (h : Profile p s V) (hs : s ≠ 0) (ht : 0 ≤ t) :
    Sundman.ordinary (f t) ∧ 1024 ≤ separation (f t) ∧
      24995/100000 * s ^ 2 < lengthAt f t ∧ lengthAt f t < 2 := by
  obtain ⟨v,hv,hT⟩ := leaves H h
  have hc := controls H hT
  have hx : gain mass 2 v 3 1024 < 1 := (smallGain hv).trans_lt (by norm_num)
  have hp := abs_pos.mpr (hs)
  have hb : (9999/10000)*|s|+
      spinFactor mass 2 v 3 1024*(size mass 1 f 0/(1-gain mass 2 v 3 1024)) ≤ ‖BoundedPair.turn f 0‖ := by
    rw [scale_zero H h,BoundedPair.turn,H.position,H.velocity.deriv,h.spin_size]
    exact margin hv hp.le
  obtain ⟨ho,hd,_,hj⟩ := hc.safe hx (mul_pos (by norm_num : (0:ℝ)<9999/10000) hp) hb ht
  rw [mul_pow,sq_abs] at hj
  exact ⟨ho,hd,by linarith only [hj,sq_pos_of_ne_zero (hs)],
    hT.short t ht⟩

end Example

end Tidal.Shear

end ThreeBody.Space
