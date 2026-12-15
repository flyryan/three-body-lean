module

public import ThreeBody.SpaceFlyoutShiftArc

/-! # Control of the inner energy and the change in spin -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
open Tidal.Shooting.Slow Tidal.Shooting.Wave
namespace Tidal.Shooting.Shift
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {s t r e p k a b R h c d : ℝ} {z w m n v : ℂ} {x y : E}
open Tilt Tilt.Kick RadialPhase
open Tidal.BoundedPair (clearance)
open Tidal.Detection (rho)
namespace Arc
variable (g : Arc p k D f)
include g

lemma middle (ht : 0 ≤ t) : ‖pair (f t)‖ ≤ 11/10 := g.toTrial.short ht

lemma product (ht : 0 ≤ t) :
    ‖pair (f t)‖ * ‖pair (deriv f t)‖ ≤ 11/10 := by
  have ha := g.toTrial.moderate ht
  rwa [Slow.impulse,norm_smul_of_nonneg (g.positive ht).le] at ha

lemma perturb (ht : 0 ≤ t) :
    ‖Bounds.field mass (f t)‖ ≤ (11/5)/clearance mass 2 f t^3 := by
  have hb := g.tail.positive ht
  apply (RadialPhase.field_estimate mass hb (g.tail.clear ht)).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  change 2*(1*1)*‖pair (f t)‖ ≤ _
  linarith only [g.middle ht]

lemma torque_size (ht : 0 ≤ t) :
    ‖moment (pair (f t)) (Bounds.field mass (f t))‖ ≤
      (121/50)/clearance mass 2 f t^3 := by
  apply (moment_le _ _).trans
  exact (mul_le_mul (g.middle ht) (g.perturb ht) (norm_nonneg _) (by norm_num)).trans
    (by apply le_of_eq;ring)

lemma momentum_change (ht : 0 ≤ t) :
    ‖BoundedPair.turn f t - BoundedPair.turn f 0‖ ≤ 1/200000 := by
  have h := g.cubic (by norm_num : (0:ℝ)<121/50)
    (m:=BoundedPair.turn f) (fun u hu => ⟨_,BoundedPair.turn_rate g.run.flight (g.future hu)
      (g.tail.apart hu),g.torque_size hu⟩) le_rfl ht
  apply h.trans
  rw [div_le_iff₀ (by have := g.fast; positivity)]
  linarith only [g.fast]

lemma change (ht : 0 ≤ t) : |k-signed f t| ≤ 1/200000 := by
  rw [abs_sub_comm,← g.toTrial.at_launch]
  have hh := Slow.component (BoundedPair.turn f t - BoundedPair.turn f 0)
  exact hh.trans (g.momentum_change ht)

lemma size (ht : 0 ≤ t) : |signed f t| ≤ 3/200000 := by
  have hr := abs_sub_le (signed f t) k 0
  rw [sub_zero,sub_zero,abs_sub_comm (signed f t)] at hr
  linarith only [hr,g.change ht,g.narrow]

lemma open_energy : instant mass g.leg.e f 0 = k^2/2 - 2 := by
  rw [RadialPhase.instant_eq (g.leg.physical (t:=0) le_rfl) (g.never le_rfl),g.run.position,
    g.run.velocity.deriv,specific,initial_pair,velocity_pair,norm_smul,normal_norm,
    base_norm,Tilt.Kick.central,Real.norm_eq_abs,mul_one,sq_abs,div_one]

lemma binding_shift (ht : 0 ≤ t) :
    |instant mass g.leg.e f t - instant mass g.leg.e f 0| ≤ 1/220000 := by
  suffices hh : ‖instant mass g.leg.e f t - instant mass g.leg.e f 0‖ ≤
      (11/5)/(491000*p) by
    rw [Real.norm_eq_abs] at hh
    apply hh.trans
    rw [div_le_iff₀ (by have := g.fast;positivity)]
    linarith only [g.fast]
  apply g.cubic (m:=instant mass g.leg.e f) (by norm_num) _ le_rfl ht
  intro u hu
  refine ⟨_,Slow.energy_rate g.run.flight (g.future hu) (g.never hu),?_⟩
  rw [Real.norm_eq_abs]
  apply (abs_real_inner_le_norm _ _).trans
  have hh := g.tail.positive hu
  apply (mul_le_mul_of_nonneg_left (RadialPhase.field_estimate mass hh
    (g.tail.clear hu)) (norm_nonneg _)).trans
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [show mass.G*mass.m₁ = 1 by norm_num [mass]]
  linarith only [g.product hu]

lemma near_energy (ht : 0 ≤ t) :
    |instant mass g.leg.e f t + 2| ≤ 1/200000 := by
  have he := abs_le.mp (g.binding_shift ht)
  rw [g.open_energy] at he
  have hk := abs_le.mp g.narrow
  rw [abs_le]
  constructor <;> linarith only [he.1,he.2,sq_nonneg k,sq_le_sq' hk.1 hk.2]

end Arc

end Tidal.Shooting.Shift

end ThreeBody.Space
