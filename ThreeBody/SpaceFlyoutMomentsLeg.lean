module

public import ThreeBody.SpaceFlyoutMomentsScaled

/-! # Uniform frame for the force over two consecutive passes -/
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
lemma late_date (hk : |k| ≤ 1/100000) (hn : 129 ≤ n) : 202 ≤ F.date n := by
  have hh : (129:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [(calendar F hk n).1,hh]

lemma span_step (hk : |k| ≤ 1/100000) (hn : 129 ≤ n) :
    span p (F.date (n+1)) ≤ 10078/10000*span p (F.date n) := by
  have hp := zero_le_one.trans F.trial.fast
  unfold span
  linarith only [mul_le_mul_of_nonneg_left (late_date F hk hn) hp,
    mul_le_mul_of_nonneg_left (period F hk n).2 hp,hp]

lemma block (hk : |k| ≤ 1/100000) (hn : 129 ≤ n)
    (hs : s ∈ Icc (F.tick n) (F.tick (n+1))) :
    9939/10000*span p (F.date n) ≤ track F s ∧
      track F s ≤ 1008/1000*span p (F.date n) := by
  have h₁ : 500+9939/10000*p*F.date n ≤ track F s :=
    (track_order F (F.tick_nonneg n)).1.trans (track_grows F (F.tick_nonneg n) hs.1)
  have h₂ : track F s ≤ 500+100001/100000*p*F.date (n+1) :=
    (track_grows F ((F.tick_nonneg n).trans hs.1) hs.2).trans
      (track_order F (F.tick_nonneg (n+1))).2
  have hc := span_step F hk hn
  have hw := span_pos F.trial.fast (F.date_pos n).le
  unfold span at *
  constructor <;> linarith only [h₁,h₂,hc,hw]

/-- A small adverse torque is allowed, including during a close approach. -/
lemma instant_bounds {W Y : ℝ} (hy : 0 < Y)
    (h : 9939/10000*Y ≤ R ∧ R ≤ 1008/1000*Y)
    (hw : |W*R^3-36/25*r^2| ≤ 16/100000) (hc : |c| ≤ 7/100000) :
    89967/100000 ≤ (1008/1000*Y)^3*W + 3/25*(15/2-12*r^2+c) ∧
    (9939/10000*Y)^3*W + 3/25*(15/2-12*r^2+c) ≤ 90017/100000 := by
  have hr := (show 0 < 9939/10000*Y by positivity).trans_le h.1
  have h₁ := pow_le_pow_left₀ (by positivity) h.1 3
  have h₂ := pow_le_pow_left₀ hr.le h.2 3
  obtain ⟨hw₁,hw₂⟩ := abs_le.mp hw
  obtain ⟨hc₁,hc₂⟩ := abs_le.mp hc
  rcases le_total 0 W with hW|hW
  · constructor <;> linarith only [hw₁,hw₂,hc₁,hc₂,
      mul_le_mul_of_nonneg_right h₁ hW,mul_le_mul_of_nonneg_right h₂ hW]
  have he : (1008/1000*Y)^3 ≤ 2*R^3 :=
    by linarith only [h₁,pow_nonneg hy.le 3]
  constructor
  · linarith only [mul_le_mul_of_nonpos_right he hW,hw₁,hc₁,sq_nonneg r]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (9939/10000*Y)^3 by positivity)
    hW,sq_nonneg r,hc₂]

end Tidal.Shooting.Moments

end ThreeBody.Space
