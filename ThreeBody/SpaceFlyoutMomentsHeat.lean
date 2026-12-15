module

public import ThreeBody.SpaceFlyoutMomentsTide

/-! # A local bound for the change of energy on any interval of regularized time -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed separation)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
open Tidal.Shooting.Slow Tidal.Shooting.Depth
namespace Tidal.Shooting.Moments
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {n m i : ℕ} {φ : ℝ → ℝ} {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Tilt Tilt.Kick
open Tidal.BoundedPair (clearance)
open Tidal.Detection (rho)
open Tidal.RadialPhase (lenz pairing)
variable (F : Sweep p k)
/-- The factor r from the tidal acceleration vanishes at a contact.
It is precisely the weight needed to integrate in physical time. -/
lemma power_bound (hs : 0 ≤ s) :
    ‖(F.point s).dh‖ ≤ (11/5)*F.radius s / clearance mass 2 F.f (F.α s)^3 := by
  have ht := F.ray.nonneg hs
  have hd := F.trial.tail.positive ht
  rw [Real.norm_eq_abs,Point.dh,Sweep.point,observed_F]
  apply (abs_real_inner_le_norm _ _).trans
  apply (mul_le_mul (F.trial.moderate ht)
    (RadialPhase.field_estimate mass hd (F.trial.tail.clear ht)) (norm_nonneg _) (by norm_num)).trans
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  change 11/10 * (2*(1*1)*F.radius s) ≤ _
  exact le_of_eq (by ring)

lemma change (hs : 0 ≤ s) (ht : s ≤ t) :
    |F.heat t-F.heat s| ≤ (11/5)/((99/50*p)*clearance mass 2 F.f (F.α s)^2) := by
  let b := 99/50*p
  let W := fun z => (11/5)/(b*clearance mass 2 F.f (F.α z)^2)
  have hp := zero_lt_one.trans_le F.trial.fast
  have hb : 0 < b := by unfold b; positivity
  have hh : ‖F.heat t-F.heat s‖ ≤ W s - W t := by
    apply displacement ht
    intro u hu
    have hx := hs.trans hu.1
    have hy := F.ray.nonneg hx
    have hz := F.trial.tail.positive hy
    have hr := (F.size hx).1
    have ha : HasDerivAt F.α (F.radius u) u := F.ray.rate u hx
    have hc := (F.trial.tail.clear_rate F.trial.run.flight hy).comp u ha
    refine ⟨_,_,Steps.work_rate F hx,
      (hasDerivAt_const u (11/5:ℝ)).div ((hc.pow 2).const_mul b)
        (mul_ne_zero hb.ne' (pow_ne_zero _ hz.ne')),?_⟩
    apply (power_bound F hx).trans
    simp only [Function.comp_apply]
    field_simp
    have hw := mul_le_mul_of_nonneg_right (Shift.Cost.lower F.trial hy) hr
    unfold b
    norm_num
    linarith only [mul_le_mul_of_nonneg_right hw hz.le]
  rw [Real.norm_eq_abs] at hh
  exact hh.trans (sub_le_self _ (by
    have := F.trial.tail.positive (F.ray.nonneg (hs.trans ht))
    unfold W
    positivity))

lemma tiny_change (hs : 0 ≤ s) :
    |F.heat s-F.heat 0| ≤ 1/220000 := by
  apply (change F le_rfl hs).trans
  rw [F.ray.start,clearance,initial_radius F.trial.run,
    div_le_iff₀ (by have := F.trial.fast; norm_num; positivity)]
  linarith only [F.trial.fast]

lemma initial_heat : F.heat 0 = k^2/2-2 := by
  rw [Sweep.heat,F.ray.start]
  exact congrArg Point.h F.trial.initial_value

lemma thermal (hk : |k| ≤ 1/100000) (hs : 0 ≤ s) : |F.heat s+2| ≤ 1/200000 := by
  have he := abs_le.mp (tiny_change F hs)
  rw [initial_heat] at he
  rw [abs_le]
  constructor <;> linarith only [he.1,he.2,sq_nonneg k,sq_le_sq' (abs_le.mp hk).1 (abs_le.mp hk).2]

end Tidal.Shooting.Moments

end ThreeBody.Space
