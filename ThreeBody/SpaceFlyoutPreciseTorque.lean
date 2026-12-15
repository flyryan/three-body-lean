module

public import ThreeBody.SpaceFlyoutPreciseDenominator

/-! # Direction and torque on a late pass -/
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
namespace Tidal.Shooting.Precise
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {n m i : ℕ} {φ : ℝ → ℝ} {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Tilt Tilt.Kick
open Tidal.BoundedPair (clearance)
open Tidal.Detection (rho)
open Tidal.RadialPhase (lenz pairing)
variable (F : Sweep p k)

open Tidal.Shooting.Moments
open Tidal.RadialPhase (reaction vector)
lemma late_projection (hr : 0 ≤ r) (hx : ‖x-r • base‖ ≤ 12/10^9)
    (hu : r ≤ 11/10) (hy : ‖y-axis‖ ≤ 2/10^8) (hn : ‖y‖ = 1) :
    |⟪x,y⟫ - 3/5*r| ≤ 34/10^9 ∧ |moment x y 2 - 4/5*r| ≤ 34/10^9 := by
  have hb := abs_real_inner_le_norm (x-r • base) y
  have hc := abs_real_inner_le_norm base (y-axis)
  have hm := (Slow.component _).trans (moment_le (x-r • base) y)
  have hs := (Slow.component _).trans (moment_le base (y-axis))
  rw [hn,mul_one,inner_sub_left,real_inner_smul_left] at hb
  rw [base_norm,one_mul,inner_sub_right,
    show ⟪base,axis⟫ = 3/5 by norm_num [base,axis,dot3]] at hc
  rw [hn,mul_one,show moment (x-r • base) y 2 = moment x y 2 - r*moment base y 2 by
    simp [moment];ring] at hm
  rw [base_norm,one_mul,show moment base (y-axis) 2 = moment base y 2 - 4/5 by
    norm_num [moment,base,axis]] at hs
  have h (v w q : ℝ) (hv : |v-r*w| ≤ ‖x-r • base‖) (hw : |w-q| ≤ ‖y-axis‖) :
      |v-q*r| ≤ 34/10^9 := by
    rw [show v-q*r = (v-r*w)+r*(w-q) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg hr]
    exact (add_le_add (hv.trans hx)
      (mul_le_mul hu (hw.trans hy) (abs_nonneg _) (by norm_num))).trans (by norm_num)
  exact ⟨h _ _ _ hb hc,h _ _ _ hm hs⟩

lemma late_quad (hr : 0 ≤ r) (hx : ‖x-r • base‖ ≤ 12/10^9)
    (hu : r ≤ 11/10) (hy : ‖y-axis‖ ≤ 2/10^8) (hn : ‖y‖ = 1) (hx' : ‖x‖ = r) :
    |orientation x y - 12/25*r^2| ≤ 65/10^9 := by
  obtain ⟨h₁,h₂⟩ := late_projection hr hx hu hy hn
  have hm := (Slow.component _).trans (moment_le x y)
  rw [hx',hn,mul_one] at hm
  rw [orientation,show ⟪x,y⟫*moment x y 2-12/25*r^2 =
    (⟪x,y⟫-3/5*r)*moment x y 2 + 3/5*r*(moment x y 2-4/5*r) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ 3/5*r by positivity)]
  exact (add_le_add (mul_le_mul h₁ (hm.trans hu) (abs_nonneg _) (by norm_num))
    (mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 3/5)) h₂
      (abs_nonneg _) (by norm_num))).trans (by norm_num)

lemma torque_error (hk : |k| ≤ 1/100000) (hs : 0 ≤ s)
    (hb : 30000 ≤ Moments.track F s) (hj : |target p k| ≤ 1/10^9) :
    |drive (F.f (F.α s)) * Moments.track F s^3 - 36/25*F.radius s^2| ≤ 21/10^8 := by
  have ht := F.ray.nonneg hs
  have hh := F.trial.tail.apart ht
  have he := late_model hh hb (F.trial.short ht)
  have hd := late_quad (F.size hs).1 (late_face F hk hs hb hj) (F.size hs).2
    (axis_refined F.trial ht) (face_norm (far F.trial ht)) rfl
  change |drive (F.f (F.α s)) * size (F.f (F.α s))^3 - _| ≤ _
  rw [scaled hh (far F.trial ht)]
  generalize factorQ (plus (F.f (F.α s))) (minus (F.f (F.α s))) = b at he ⊢
  change |orientation _ (face (Flyout.offset mass (F.f (F.α s)))) - _| ≤ _ at hd
  generalize orientation (pair (F.f (F.α s))) (face (Flyout.offset mass (F.f (F.α s)))) = w at hd ⊢
  have hc : |b| ≤ 301/100 := by
    rw [abs_le];constructor <;>linarith only [(abs_le.mp he).1,(abs_le.mp he).2]
  rw [show w*b - 36/25*F.radius s^2 =
    (w-12/25*F.radius s^2)*b+12/25*F.radius s^2*(b-3) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ 12/25*F.radius s^2 by positivity)]
  have hq := pow_le_pow_left₀ (F.size hs).1 (F.size hs).2 2
  exact (add_le_add (mul_le_mul hd hc (abs_nonneg _) (by norm_num))
    (mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 12/25)) he
      (abs_nonneg _) (by norm_num))).trans (by norm_num)

end Tidal.Shooting.Precise

end ThreeBody.Space
