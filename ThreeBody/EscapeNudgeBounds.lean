module

public import ThreeBody.EscapeNudgeMap

/-! # Uniform lower and upper bounds on the signed momentum displacement -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {u w y v : ℂ} {h B s δ : ℝ}
namespace Nudge

structure Room (B h s : ℝ) : Prop where
  big : 1 ≤ B
  lo : -B ≤ h
  hi : h ≤ 0
  pos : 0 ≤ s
  small : B*s ≤ 1/8

lemma cross_le (u w : ℂ) : |cross u w| ≤ ‖u‖*‖w‖ := by
  have ha : cross u w = ⟪Complex.I*u,w⟫ := by
    simp only [cross,Complex.inner,map_mul,Complex.mul_re,Complex.mul_im,
      Complex.conj_re,Complex.conj_im,Complex.I_re,Complex.I_im]
    ring
  rw [ha]
  simpa only [norm_mul,Complex.norm_I,one_mul] using abs_real_inner_le_norm (Complex.I*u) w

lemma near_origin (hb : 1 ≤ B) (hu : B*‖u‖^2 ≤ 1/8) : ‖u‖ ≤ 1 := by
  exact le_of_sq_le_sq
    (by linarith only [hu,mul_le_mul_of_nonneg_right hb (sq_nonneg ‖u‖)]) zero_le_one

lemma speed_bound (hn : h ≤ 0) (he : ‖w‖^2 - h*‖u‖^2 = 1) : ‖w‖ ≤ 1 := by
  exact le_of_sq_le_sq
    (by linarith only [he,mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg ‖u‖)]) zero_le_one

namespace Room
variable (P : Room B h s)
include P

lemma small_s : s ≤ 1/8 := (le_mul_of_one_le_left P.pos P.big).trans P.small
lemma le_one : s ≤ 1 := by linarith only [P.small_s]

lemma size : |h| ≤ B := by
  rw [abs_of_nonpos P.hi]
  linarith only [P.lo]

lemma size_step : |h*s| ≤ 1/8 := by
  rw [abs_mul,abs_of_nonneg P.pos]
  exact (mul_le_mul_of_nonneg_right P.size P.pos).trans P.small

lemma rad_close : rad h s ≤ 1 + s := by
  have hh := (abs_le.mp P.size_step).1
  unfold rad
  linarith only [mul_le_mul_of_nonneg_right hh P.pos,P.pos]

lemma scale_interval : 0 < scale h s ∧ scale h s ≤ 1 ∧ |scale h s - 1| ≤ s := by
  have hr : 1 ≤ √(rad h s) := by
    rw [le_sqrt zero_le_one (zero_le_one.trans (rad_one P.hi s)),one_pow]
    exact rad_one P.hi s
  have hg := zero_lt_one.trans_le hr
  have ht : √(rad h s) ≤ 1+s := by
    rw [sqrt_le_iff]
    exact ⟨add_nonneg zero_le_one P.pos,
      by linarith only [P.rad_close,P.pos,sq_nonneg s]⟩
  have hs : scale h s ≤ 1 := inv_le_one_of_one_le₀ hr
  refine ⟨inv_pos.mpr hg,hs,?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hs),scale]
  have ho := mul_le_mul_of_nonneg_left hr P.pos
  rw [neg_sub,sub_le_comm,← one_div,le_div_iff₀ hg]
  linarith only [ho,ht]

lemma gain_bounds (hu : B*‖u‖^2 ≤ 1/8) (he : ‖w‖^2-h*‖u‖^2 = 1) :
    1/2 ≤ gain u w h s ∧ gain u w h s ≤ 2 := by
  have hh : |cross u w| ≤ 1 :=
    (cross_le _ _).trans ((mul_le_mul (near_origin P.big hu) (speed_bound P.hi he)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hv : |h*s*cross u w| ≤ 1/8 := by
    rw [abs_mul]
    exact (mul_le_mul P.size_step hh (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)
  have h₁ := mul_le_mul_of_nonneg_right P.lo (sq_nonneg ‖u‖)
  have h₂ := mul_nonpos_of_nonpos_of_nonneg P.hi (sq_nonneg ‖u‖)
  unfold gain
  constructor <;> linarith only [h₁,h₂,hu,(abs_le.mp hv).1,(abs_le.mp hv).2]

lemma shifts (hu : B*‖u‖^2 ≤ 1/8) (he : ‖w‖^2-h*‖u‖^2 = 1) :
    s/4 ≤ shift u w h s ∧ shift u w h s ≤ 2*s := by
  have hr := rad_one P.hi s
  have hp := zero_lt_one.trans_le hr
  have hd : rad h s ≤ 2 := by linarith only [P.rad_close,P.le_one]
  obtain ⟨hl,hh⟩ := P.gain_bounds hu he
  rw [shift,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hl P.pos,
    mul_le_mul_of_nonneg_left hh P.pos,mul_le_mul_of_nonneg_left hr P.pos,
    mul_le_mul_of_nonneg_left hd P.pos]

end Room
end Nudge

end ThreeBody.Release.Escape
