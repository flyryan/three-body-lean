module

public import ThreeBody.SpatialSpacingError

/-! # Comparing the angular momentum gained in one full swing -/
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

lemma price (hu : 0 < u) (hb : 1 ≤ b) (hd : 0 < δ)
    (hs : u ≤ s) (ht : s ≤ t) (hv : t-s ≤ 5) :
    u^2*(3*(δ/b)/runway b s - 3*(δ/b)/runway b t) ≤ 100*b*δ := by
  have hq := lower hb hu hs
  have hw := lower hb hu (hs.trans ht)
  have he := mul_le_mul hq hw (by positivity) ((by positivity : 0 < u/3).le.trans hq)
  have hx : 0 < runway b s := lt_of_lt_of_le (by positivity) hq
  have hy : 0 < runway b t := lt_of_lt_of_le (by positivity) hw
  have hp := zero_lt_one.trans_le hb
  rw [show 3*(δ/b)/runway b s - 3*(δ/b)/runway b t =
    (27/20*δ*(t-s))/(runway b s*runway b t) by
      field_simp
      unfold runway
      ring]
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  have h₁ := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ u^2*δ)
  have h₂ := mul_le_mul_of_nonneg_left he hd.le
  have h₃ := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ δ*(runway b s*runway b t))
  linarith only [h₁,h₂,h₃,mul_pos (sq_pos_of_pos hu) hd]

lemma turn (K : Sweep.Matched F G b δ) (n : ℕ) :
    ((n:ℝ)+1)^2 * |(F.spin (F.tick (n+1)) - G.spin (F.tick (n+1))) -
      (F.spin (F.tick n) - G.spin (F.tick n))| ≤ 100*b*δ := by
  have ht := (F.ticks (Nat.lt_succ_self n)).le
  have he := (component _).trans (K.joint.rotation_difference (F.tick_nonneg n) ht)
  exact (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans
    (price (by positivity) K.joint.speed K.joint.pos (F.tick_range n).1 ht (duration F n))

def swing (F : Sweep p k) (n : ℕ) := F.reading (n+1)-F.reading n

theorem swing_bound (K : Sweep.Matched F G b δ) (n : ℕ)
    (hd : 500*b*((n:ℝ)+1)*δ < 1) :
    ((n:ℝ)+1)^2*|swing F n-swing G n| ≤ 162100*b*δ := by
  have hu : 1 ≤ (n:ℝ)+1 := le_add_of_nonneg_left (by positivity)
  have hr := shift K hu n ⟨(F.tick_range n).1, by linarith only [(F.tick_range n).2,hu]⟩
    (G.tick_range n).1 hd
  have hf := F.tick_range (n+1)
  have hg := G.tick_range (n+1)
  rw [Nat.cast_add,Nat.cast_one] at hf hg
  have hs := shift K hu (n+1)
    ⟨by linarith only [hf.1],by linarith only [hf.2,hu]⟩ (by linarith only [hg.1]) hd
  have ht := turn K n
  rw [←abs_of_nonneg (sq_nonneg ((n:ℝ)+1)),←abs_mul,abs_le] at hr hs ht ⊢
  unfold swing
  unfold Sweep.reading at hr hs ⊢
  constructor <;> linarith only [hr.1,hr.2,hs.1,hs.2,ht.1,ht.2]

end Tidal.Shooting.Slow.Spacing

end ThreeBody.Space
