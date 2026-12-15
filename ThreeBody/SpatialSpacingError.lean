module

public import ThreeBody.SpatialSpacingPhase

/-! # The angular momentum cost of shifting one arrival time -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Spacing
open Variation
variable {k l b T s t δ : ℝ}
open Burrau (moment)
open Tilt (mass axis base normal)
open RadialPhase (reaction)
variable {p q r a : ℝ} {φ : ℝ → ℝ}

variable {F : Sweep p k} {G : Sweep q l} {u : ℝ}

lemma duration (F : Sweep p k) (n : ℕ) : F.tick (n+1) - F.tick n ≤ 5 := by
  have hx := (F.travel (F.tick_nonneg n) (F.ticks (Nat.lt_succ_self n)).le).1
  rw [F.mark,F.mark,Sweep.phaseMark,Sweep.phaseMark,Nat.cast_succ] at hx
  change F.tick n.succ - F.tick n ≤ 5
  linarith only [hx,pi_lt_four]

lemma lower (hb : 1 ≤ b) (hu : 0 < u) (hs : u ≤ s) : u/3 ≤ runway b s := by
  unfold runway
  linarith only [hs,hu,mul_le_mul_of_nonneg_right hb (hu.le.trans hs)]

lemma upper (hb : 1 ≤ b) (hu : 1 ≤ u) (hs : s ≤ 10*u) :
    runway b s ≤ 500*b*u := by
  unfold runway
  linarith only [mul_le_mul_of_nonneg_left hs (zero_le_one.trans hb),
    mul_le_mul hb hu zero_le_one (zero_le_one.trans hb)]

lemma shift_price (hu : 0 < u) (hb : 1 ≤ b) (hd : 0 < δ)
    (hs : u ≤ s) (ht : s ≤ t) (h : t-s ≤ 1000*b*u*δ) :
    u^2*(3/(runway b s)^3*(t-s)) ≤ 81000*b*δ := by
  have hq := lower hb hu hs
  have ho := pow_le_pow_left₀ (by positivity) hq 3
  have ha := div_le_div_of_nonneg_left (by norm_num : 0 ≤ (3:ℝ))
    (by positivity) ho
  have he := mul_le_mul ha h (sub_nonneg.mpr ht) (by positivity)
  apply (mul_le_mul_of_nonneg_left he (sq_nonneg u)).trans
  field_simp
  linarith

lemma shift (K : Sweep.Matched F G b δ) (hu : 1 ≤ u) (m : ℕ)
    (hf : F.tick m ∈ Icc u (10*u)) (hg : u ≤ G.tick m)
    (hd : 500*b*u*δ < 1) :
    u^2 * |G.spin (F.tick m)-G.reading m| ≤ 81000*b*δ := by
  have he := mul_le_mul_of_nonneg_right (upper K.joint.speed hu hf.2) K.joint.pos.le
  have hh := tick_error K m (he.trans_lt hd)
  have hc : |F.tick m-G.tick m| ≤ 1000*b*u*δ := by linarith only [hh,he]
  have hp := zero_lt_one.trans_le hu
  rcases le_total (F.tick m) (G.tick m) with ht|ht
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht)] at hc
    rw [abs_sub_comm]
    have hx := (component _).trans (Sweep.band_motion (F.tick_nonneg m) ht K.joint.speed
      K.joint.second K.joint.second_law)
    exact (mul_le_mul_of_nonneg_left hx (sq_nonneg u)).trans
      (shift_price hp K.joint.speed K.joint.pos hf.1 ht hc)
  rw [abs_of_nonneg (sub_nonneg.mpr ht)] at hc
  have hx := (component _).trans (Sweep.band_motion (G.tick_nonneg m) ht K.joint.speed
    K.joint.second K.joint.second_law)
  exact (mul_le_mul_of_nonneg_left hx (sq_nonneg u)).trans
    (shift_price hp K.joint.speed K.joint.pos hg ht hc)

end Tidal.Shooting.Slow.Spacing

end ThreeBody.Space
