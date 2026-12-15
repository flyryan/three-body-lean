module

public import ThreeBody.SpaceFlyoutTuneInverse

/-! # A global correction with explicitly bounded rounding errors -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Arithmetic Burrau
open Tidal.Shooting
open Tidal.Shooting.Tilt (mass initial base normal)
namespace Enclosures
namespace Tune
open Detect (cut cut_in)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {z : ℝ → Phase}
  {p k l e t s r : ℝ} {a : Number} {i j m n b : ℕ} {u : ℚ}
variable {d : Dial} {g : ℝ → ℝ} {w : Number} {c : Number}

def clip (q : ℚ) := max (-(1/100)) (min (1/100) q)

lemma clip_range (u : ℚ) : |(clip u:ℝ)| ≤ 1/100 := by
  have h : |clip u| ≤ 1/100 := by
    rw [clip,abs_le]
    exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  have h' := (Rat.cast_le (K:=ℝ)).mpr h
  simpa only [Rat.cast_abs,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using h'

lemma clip_bound (hk : |k| ≤ 1/100) (u : ℚ) : |(clip u:ℝ)-k| ≤ |(u:ℝ)-k| := by
  have h := abs_le.mp hk
  simp only [clip,Rat.cast_max,Rat.cast_min,Rat.cast_neg,Rat.cast_div,
    Rat.cast_ofNat,Rat.cast_one]
  rcases le_total (1/100:ℝ) (u:ℝ) with ha|ha
  · rw [min_eq_left ha,max_eq_right (by norm_num),
      abs_of_nonneg (sub_nonneg.mpr h.2),abs_of_nonneg (sub_nonneg.mpr (h.2.trans ha))]
    linarith only [ha]
  rw [min_eq_right ha]
  rcases le_total ((u:ℝ)) (-(1/100)) with hb|hb
  · rw [max_eq_left hb,abs_of_nonpos (sub_nonpos.mpr h.1),
      abs_of_nonpos (sub_nonpos.mpr (hb.trans h.1))]
    linarith only [hb]
  rw [max_eq_right hb]

lemma seven (b : ℕ) :
    (Search.noise b:ℝ)/160 + 2*(Search.noise (b+11):ℝ) ≤ (Search.noise (b+7):ℝ) := by
  have hp := Search.noise_pos b
  rw [show Search.noise (b+11) = Search.noise b * (1/2:ℚ)^11 by
    unfold Search.noise;rw [pow_add],
    show Search.noise (b+7) = Search.noise b * (1/2:ℚ)^7 by unfold Search.noise;rw [pow_add]]
  norm_num
  linarith only [hp]

/-- All arithmetic that computes the updated trial is rational. The
spin observation and the request may use independent error bounds. -/
theorem step_error (G : Slice d g) (h : Matches g r k)
    {J W : ℚ} (hu : |(u:ℝ)| ≤ 1/100) (he : |(u:ℝ)-k| ≤ (Search.noise b:ℝ))
    (hj : |Slow.target (g u) u - J| ≤ (Search.noise (b+11):ℝ))
    (hw : |r-W| ≤ (Search.noise (b+11):ℝ)) :
    |(clip (u-J+W):ℝ)-k| ≤ (Search.noise (b+7):ℝ) := by
  apply (clip_bound h.1 _).trans
  rw [Rat.cast_add,Rat.cast_sub]
  have hx := abs_le.mp (G.correction h hu)
  apply le_trans _ (seven b)
  rw [abs_le]
  obtain ⟨ha,hb⟩ := abs_le.mp hj
  obtain ⟨hc,hd⟩ := abs_le.mp hw
  constructor <;> linarith only [he,hx.1,hx.2,ha,hb,hc,hd]

end Tune
end Enclosures

end ThreeBody.Space
