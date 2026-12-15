module

public import ThreeBody.SpatialTuneClocks

/-! # The small cost of matching by pass number instead of time -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Shooting.Slow
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt clearance Floor)
open RadialPhase (Leg Frequency Clock lenz pairing instant)
open Tilt (mass initial axis base normal)
variable {D D' : Set ℝ} {Q V P Z : Triple3} {f g : ℝ → Triple3}
  {x y w W U A B C : E} {L v l h θ : ℝ} {p q : ℝ}

namespace Sweep
variable (H : Sweep p k)

lemma motion_error {δ : ℝ} (hb : 1 ≤ b) (hd : 0 < δ)
    (hs : 0 ≤ s) (hu : 8/5*(t-s) ≤ runway b s*δ/20*s) :
    3/(runway b s)^3*(t-s) ≤ δ/(4*runway b s) := by
  have hw : 0 < runway b s := lt_of_lt_of_le (by norm_num) (runway_floor hb hs)
  have he : 9/20*s ≤ runway b s := by
    unfold runway
    linarith only [mul_le_mul_of_nonneg_right hb hs]
  have ht := mul_le_mul_of_nonneg_left he (mul_pos hw hd).le
  field_simp
  linarith only [hu,ht,mul_pos hd (sq_pos_of_pos hw)]

namespace Matched
variable {δ : ℝ} {F : Sweep p k} {G : Sweep q l} (K : Matched F G b δ)
include K

lemma tick_shift (n : ℕ) (hs : s = min (F.tick n) (G.tick n)) :
    8/5*|F.tick n - G.tick n| ≤ runway b s*δ/20*s := by
  rcases le_total (F.tick n) (G.tick n) with h|h
  · rw [min_eq_left h] at hs
    subst s
    have hv := (G.travel (F.tick_nonneg n) h).1
    rw [G.mark,←F.mark] at hv
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact (hv.trans (le_abs_self _)).trans (K.clocks (F.tick_nonneg n))
  rw [min_eq_right h] at hs
  subst s
  have hv := (F.travel (G.tick_nonneg n) h).1
  rw [F.mark,←G.mark] at hv
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  have he := K.clocks (G.tick_nonneg n)
  rw [abs_sub_comm] at he
  exact (hv.trans (le_abs_self _)).trans he

lemma shifts (n : ℕ) (hs : s = min (F.tick n) (G.tick n)) :
    |(F.reading n - G.reading n) - (F.spin s-G.spin s)| ≤ δ/(4*runway b s) := by
  have hu := K.tick_shift n hs
  rcases le_total (F.tick n) (G.tick n) with h|h
  · rw [min_eq_left h] at hs
    subst s
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)] at hu
    rw [reading,reading,sub_sub_sub_cancel_left,abs_sub_comm]
    exact (component _).trans ((band_motion (F.tick_nonneg n) h K.joint.speed K.joint.second
      K.joint.second_law).trans (motion_error K.joint.speed K.joint.pos (F.tick_nonneg n) hu))
  rw [min_eq_right h] at hs
  subst s
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at hu
  rw [reading,reading,sub_sub_sub_cancel_right]
  exact (component _).trans ((band_motion (G.tick_nonneg n) h K.joint.speed K.joint.first
    K.joint.first_law).trans (motion_error K.joint.speed K.joint.pos (G.tick_nonneg n) hu))

end Matched

end Sweep

end Tidal.Shooting.Slow

end ThreeBody.Space
