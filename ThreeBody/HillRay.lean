module

public import ThreeBody.HillScale

/-! # An excluded interval on every ordinary ray of collinear records -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Hill
variable {s z : Triple}

variable [CompleteSpace E]

theorem cubic (hh : 0 < h) (hs : positive s) (he : potential M s = h) (hr : 0 < r)
    (hx : r • s ∈ closure (possible E M h)) :
    r^3 * gain M h s ≤ h * (1-r) := by
  have hp := scaled_positive hs hr
  have hl := strictly_inside hh hp hx
  have ha := closure_gap hh hp hx
  rw [scaled_potential,he] at hl ha
  have hw : r < 1 := by
    apply lt_of_mul_lt_mul_left _ hh.le
    rw [mul_one]
    exact (lt_div_iff₀ hr).mp hl
  have hv := mul_le_mul_of_nonneg_right (scaled_gain M hh hs hr hw.le) hr.le
  linarith only [hv,(le_div_iff₀ hr).mp ha]

/-- The endpoint at rest has scale one. Any attainable scale
and even any limit of attainable scales is at most this number. -/
def cutoff (M : Masses) (h : ℝ) (s : Triple) := max (1/2) (1-gain M h s/(8*h))

theorem cutoff_lt (M : Masses) (hh : 0 < h) (hs : positive s) : cutoff M h s < 1 :=
  max_lt (by norm_num) (sub_lt_self _ (div_pos (gain_pos M hh hs) (by positivity)))

theorem radial_limit (hh : 0 < h) (hs : positive s) (he : potential M s = h) (hr : 0 < r)
    (hx : r • s ∈ closure (possible E M h)) : r ≤ cutoff M h s := by
  rcases le_total r (1/2) with hw|hw
  · exact le_max_of_le_left hw
  apply le_max_of_le_right
  rw [le_sub_comm,div_le_iff₀ (by positivity)]
  have hc := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hw 3)
    (gain_pos M hh hs).le
  linarith only [hc,cubic hh hs he hr hx]

theorem excluded (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (hh : 0 < h) (hs : positive s) (hl : OnLine s)
    (he : potential M s = h) (h₁ : cutoff M h s < r) (h₂ : r < 1) :
    r • s ∈ lineSet ∧ positive (r • s) ∧ h < potential M (r • s) ∧
      r • s ∉ closure (possible E M h) := by
  have hr : 0 < r := lt_trans (by norm_num : (0:ℝ) < 1/2)
    (lt_of_le_of_lt (le_max_left _ _) h₁)
  have hp := scaled_positive hs hr
  refine ⟨⟨scaled_line hl r,hp.1.le,hp.2.1.le,hp.2.2.le⟩,hp,?_,
    fun hx => h₁.not_ge (radial_limit hh hs he hr hx)⟩
  rw [scaled_potential,he,lt_div_iff₀ hr]
  exact mul_lt_of_lt_one_right hh h₂

theorem misses_every_shape (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (M : Masses) (hh : 0 < h) (hs : positive s) (hl : OnLine s) :
    ∃ k : ℝ, 0 < k ∧ k • s ∈ lineSet ∧ positive (k • s) ∧ h < potential M (k • s) ∧
      k • s ∉ closure (possible E M h) := by
  let a := potential M s/h
  have ha := div_pos (potential_pos M hs) hh
  have hn : potential M (a • s) = h := by
    rw [scaled_potential]
    exact div_div_cancel₀ (potential_pos M hs).ne'
  have hp := scaled_positive hs ha
  obtain ⟨r,hr,hw⟩ := exists_between (cutoff_lt M hh hp)
  have h₁ : 0 < r := lt_trans (by norm_num : (0:ℝ) < 1/2)
    (lt_of_le_of_lt (le_max_left _ _) hr)
  refine ⟨r*a,mul_pos h₁ ha,?_⟩
  rw [mul_smul]
  exact excluded E hh hp (scaled_line hl a) hn hr hw

end Hill

end ThreeBody.Release
