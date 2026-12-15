module

public import ThreeBody.SpaceFlyoutMomentsPulse

/-! # The late sign change on every sufficiently small right perturbation -/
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

/-- A scale-free neighborhood on the upper side of the selected launch. -/
structure Fine (g : Curve φ) (k : ℝ) : Prop where
  right : g.tuned < k
  close : (φ k)^3 * (k-g.tuned) ≤ 1/1200000

structure Across (g : Curve φ) (k : ℝ) (n : ℕ) : Prop extends Fine g k where
  late : 129 ≤ n
  after : g.contact (n+1) < k
  before : k ≤ g.contact n

namespace Fine
variable (H : Fine g k)
include H

lemma small : |k| ≤ 1/100000 := by
  have ht := abs_le.mp (g.chosen (Classical.choice (g.pull g.result.1))).tiny_k
  have h := mul_le_mul_of_nonneg_right (one_le_pow₀ (g.fast k) (n:=3))
    (sub_pos.mpr H.right).le
  rw [abs_le]
  constructor <;> linarith only [ht.1,ht.2,H.right,H.close,h]

lemma allowed : |k| ≤ 1/100 := H.small.trans (by norm_num)

lemma limits : 127/128*(k-g.tuned) ≤ target (φ k) k ∧
    target (φ k) k ≤ 129/128*(k-g.tuned) := by
  simpa only [g.result.2,sub_zero] using g.limit.growth H.allowed g.result.1 H.right.le

lemma positive : 0 < target (φ k) k :=
  (mul_pos (by norm_num) (sub_pos.mpr H.right)).trans_le H.limits.1

lemma early (S : Sweep (φ k) k) : Slow.measure 129 (φ k) k < 0 := by
  have h := (at_pass S H.small 129 (Or.inr le_rfl)).1
  have hw : S.date 129 ≤ 204 := (calendar S H.small 129).2.trans (by norm_num)
  have hp := g.fast k
  have hf : span (φ k) (S.date 129) ≤ 704*φ k := by
    unfold span
    linarith only [hp,mul_le_mul_of_nonneg_left hw (zero_le_one.trans hp)]
  have hm : scale (φ k) (S.date 129) ≤ 704^2*(φ k)^3 := by
    unfold scale
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (span_pos hp (S.date_pos 129).le).le hf 2) (zero_le_one.trans hp)]
  have hz := scale_pos hp (S.date_pos 129).le
  by_contra! hc
  linarith only [h,mul_nonneg hz.le hc, mul_le_mul_of_nonneg_right hm H.positive.le,
    mul_le_mul_of_nonneg_left H.limits.2 (pow_nonneg (zero_le_one.trans hp) 3),H.close]

lemma crossing : ∃ n, Across g k n := by
  obtain ⟨S⟩ := g.pull H.allowed
  have hl := (g.finite 129).reflect (g.index 129).1 H.allowed
    ((H.early S).trans_eq (g.index 129).2.symm)
  obtain ⟨n,ha,hb⟩ := g.bracket H.right
    (hl.trans_le (g.ordered.antitone (Nat.zero_le 129)))
  have hm := g.ordered.lt_iff_gt.mp (ha.trans hl)
  exact ⟨n,H,by omega,ha,hb⟩

end Fine

end Tidal.Shooting.Moments

end ThreeBody.Space
