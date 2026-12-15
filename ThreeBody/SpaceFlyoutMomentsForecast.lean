module

public import ThreeBody.SpaceFlyoutMomentsBound

/-! # A certified numerical forecast stated directly for physical launches -/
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
open Tidal.Shooting.Steps
variable {g : Curve φ}

open Tidal.Shooting.Reduce (History Above)

/-- Conditions on the launch. The two small ranges are for signed angular
momentum at infinity and displacement in velocity from the selected launch. -/
structure Band (g : Curve φ) (k : ℝ) : Prop where
  speed : φ k ≤ 1000001/1000000
  final : 4622/10^13 < target (φ k) k ∧ target (φ k) k < 4691/10^13
  offset : 4621/10^13 < k-g.tuned ∧ k-g.tuned < 46913/10^14

/-- The pass counter starts at zero. All closest times are included. -/
structure Forecast (g : Curve φ) (k : ℝ) (D : Set ℝ) (f : ℝ → Triple3) : Prop where
  attained : ∃ t, Hit f t
  time : ∀ t, Hit f t → 30729 < t ∧ t < 30978
  closest : minimum f < 1601/10^31
  ratio : 325000000 * minimum f < liminf (lengthAt f) atTop
  double : (∃ s t, s < t ∧ Hit f s ∧ Hit f t) → 118/10^30 < minimum f
  passes : ∃ τ, History g (1/2^32) k False D f τ ∧
    (∀ i : ℕ, τ i ∈ Icc (1570785/1000000*((i:ℝ)+1/2)) (1570808/1000000*((i:ℝ)+1/2))) ∧
    (∀ t, Hit f t → ∃ i : ℕ, t = τ i ∧ 19563 ≤ i ∧ i ≤ 19720)

namespace Band
variable (H : Band g k)
include H

lemma near : Fine g k := by
  have hd : 0 < k-g.tuned := lt_trans (by norm_num) H.offset.1
  refine ⟨sub_pos.mp hd,?_⟩
  exact (mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans (g.fast k)) H.speed 3)
    H.offset.2.le hd.le (by norm_num)).trans (by norm_num)

lemma right : Above g (1/2^32) k := by
  refine ⟨by norm_num,by norm_num,?_⟩
  rw [abs_le]
  constructor <;> linarith only [H.offset.1,H.offset.2]

lemma upper : 31/20*(φ k*(k-g.tuned))^3 < 1601/10^31 := by
  have hx := sub_pos.mpr H.near.right
  have hp := g.fast k
  have h := pow_le_pow_left₀ (show 0 ≤ φ k*(k-g.tuned) by positivity)
    (mul_le_mul H.speed H.offset.2.le hx.le (by norm_num)) 3
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 31/20)) (by norm_num)

lemma lower : 118/10^30 < 6/5*(φ k*(k-g.tuned))^3 := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1*(4621/10^13))
    (mul_le_mul (g.fast k) H.offset.1.le (by norm_num) (zero_le_one.trans (g.fast k))) 3
  exact lt_of_lt_of_le (by norm_num) (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 6/5))

theorem prediction (S : Sweep (φ k) k) : Forecast g k S.D S.f := by
  obtain ⟨n,h⟩ := H.near.crossing
  have hx := H.near.complete S
  have hr := Reduce.history_right H.right (report g S)
  have hd := lt_of_le_of_lt hx.cubic H.upper
  exact ⟨hx.attained,fun _ => h.pin S H.speed H.final.1 H.final.2,hd,
    by linarith only [hr.limiting.1,hd],fun he => H.lower.trans_le (hx.lower he),
    ⟨S.date,hr,calendar S h.small,fun _ => h.number S H.speed H.final.1 H.final.2⟩⟩

theorem universal : (∃ D f, MaximalFlight mass initial (Tilt.velocity (φ k) k) D f ∧
    Forecast g k D f) ∧ ∀ D f, MaximalFlight mass initial (Tilt.velocity (φ k) k) D f →
      Forecast g k D f := by
  obtain ⟨S⟩ := g.pull H.near.allowed
  refine ⟨⟨_,_,S.trial.run,H.prediction S⟩,?_⟩
  intro D f h
  obtain ⟨x,rfl,rfl⟩ := from_launch g H.near.allowed h
  exact H.prediction x

end Band

end Tidal.Shooting.Moments

end ThreeBody.Space
