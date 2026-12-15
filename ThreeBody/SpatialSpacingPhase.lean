module

public import ThreeBody.SpatialSpacingSine

/-! # Controlling the unwrapped phase over many passes -/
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

variable {F : Sweep p k} {G : Sweep q l}

lemma phase_bound (K : Sweep.Matched F G b δ) (hs : 0 ≤ s)
    (hd : runway b s*δ < 1) :
    |F.angle s-G.angle s| ≤ 2*(runway b s*δ) := by
  have hp : |F.angle s-G.angle s| ≤ π/2 := by
    by_contra! h
    have hh := (F.continuous.sub G.continuous).abs.mono (show Icc 0 s ⊆ Ici (0:ℝ) from Icc_subset_Ici_self)
    obtain ⟨u,hu,hx⟩ := intermediate_value_Icc hs hh
      (show π/2 ∈ Icc |F.angle 0-G.angle 0| |F.angle s-G.angle s| from
        ⟨by rw [F.angle_zero,G.angle_zero,sub_zero,abs_zero];positivity,h.le⟩)
    change |F.angle u-G.angle u| = π/2 at hx
    have hi := phase_error K hu.1
    have ha : |sin (F.angle u-G.angle u)| = 1 := by
      rcases (abs_eq (by positivity : 0 ≤ π/2)).mp hx with he|he
      · rw [he,sin_pi_div_two,abs_one]
      rw [he,sin_neg,abs_neg,sin_pi_div_two,abs_one]
    rw [ha] at hi
    exact hd.not_ge (hi.trans (mul_le_mul_of_nonneg_right
      (Sweep.runway_mono K.joint.speed hu.2) K.joint.pos.le))
  have hh := (Real.mul_abs_le_abs_sin hp).trans (phase_error K hs)
  have hx : (1:ℝ)/2 ≤ 2/π := by rw [le_div_iff₀ pi_pos];linarith only [Real.pi_lt_four]
  linarith only [hh,mul_le_mul_of_nonneg_right hx (abs_nonneg (F.angle s-G.angle s))]

/-- Once the two phases are known to lie on the same branch, the
arrival-time change costs just one power of the elapsed regular time. -/
lemma tick_error (K : Sweep.Matched F G b δ) (n : ℕ)
    (hd : runway b (F.tick n)*δ < 1) :
    |F.tick n-G.tick n| ≤ 2*(runway b (F.tick n)*δ) := by
  have h := phase_bound K (F.tick_nonneg n) hd
  rw [F.mark,←G.mark] at h
  rcases le_total (F.tick n) (G.tick n) with ht|ht
  · have hh := (G.travel (F.tick_nonneg n) ht).1
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht)]
    linarith only [ht,hh,h,le_abs_self (G.angle (G.tick n)-G.angle (F.tick n))]
  have hh := (G.travel (G.tick_nonneg n) ht).1
  rw [abs_of_nonneg (sub_nonneg.mpr ht)]
  linarith only [ht,hh,h,neg_le_abs (G.angle (G.tick n)-G.angle (F.tick n))]

end Tidal.Shooting.Slow.Spacing

end ThreeBody.Space
