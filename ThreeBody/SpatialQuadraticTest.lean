module

public import ThreeBody.SpatialInertiaMinimum

/-! # A single strict threshold for the quadratic lower bound -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

/-- The critical coefficient for a positive quadratic on the unit interval. -/
def threshold (I a : ℝ) := if I+a < 0 then a^2/I else -I-2*a

lemma threshold_strict {I : ℝ} (hi : 0 < I)
    (hh : ∀ u ∈ Icc (0:ℝ) 1, 0 < I + (2*a*u + b*u^2)) :
    threshold I a < b := by
  unfold threshold
  split
  · next hn =>
    have h₀ : 0 < -a := by linarith only [hi,hn]
    have hs := hh (I/(-a)) ⟨(div_pos hi h₀).le,(div_le_iff₀ h₀).mpr (by linarith only [hn])⟩
    have ha : a ≠ 0 := neg_ne_zero.mp h₀.ne'
    field_simp at hs
    rw [div_pos_iff_of_pos_right (sq_pos_of_ne_zero ha)] at hs
    rw [div_lt_iff₀ hi]
    apply lt_of_mul_lt_mul_left _ hi.le
    linarith only [hs]
  have h := hh 1 ⟨zero_le_one,le_rfl⟩
  linarith only [h]

lemma positive_quadratic {I : ℝ} (hi : 0 < I) (ht : threshold I a < b)
    (hu : u ∈ Icc (0:ℝ) 1) : 0 < I + (2*a*u + b*u^2) := by
  rcases hu.1.eq_or_lt with h|h
  · simp only [←h,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero,hi]
  have h₂ := sq_pos_of_pos h
  unfold threshold at ht
  split at ht
  · rw [div_lt_iff₀ hi] at ht
    apply pos_of_mul_pos_left _ hi.le
    linarith only [sq_nonneg (I+a*u),mul_pos (sub_pos.mpr ht) h₂]
  next hn =>
    have h₃ := mul_nonneg (not_lt.mp hn) (mul_nonneg h.le (sub_nonneg.mpr hu.2))
    linarith only [mul_pos (sub_pos.mpr ht) h₂,h₃,mul_nonneg hi.le (sq_nonneg (1-u))]

lemma trough_pos_iff {I : ℝ} (hi : 0 < I) :
    0 < I + trough a b ↔ threshold I a < b := by
  constructor
  · intro h
    exact threshold_strict hi fun _ hu => h.trans_le (add_le_add_right (trough_le _ _ hu) _)
  intro h
  obtain ⟨u,hu,he⟩ := trough_attained a b
  rw [he]
  exact positive_quadratic hi h hu

lemma slope_test (a e : ℝ) : a < slope e ↔ min (2*a) a < 2*e := by
  rw [slope,lt_max_iff,min_lt_iff]
  constructor
  · rintro (h|h)
    · exact Or.inl (by linarith only [h])
    exact Or.inr h
  rintro (h|h)
  · exact Or.inl (by linarith only [h])
  exact Or.inr h

theorem coefficient_test {I : ℝ} (hi : 0 < I) (ht : T ≠ 0) (r e : ℝ) :
    0 < initialFloor I r e T ↔
      let a := threshold I (r*T) / T^2
      0 < 2*e - min (2*a) a := by
  rw [initialFloor,trough_pos_iff hi,←div_lt_iff₀ (sq_pos_of_ne_zero ht),slope_test]
  exact (sub_pos).symm

end Horizon

end ThreeBody.Space
