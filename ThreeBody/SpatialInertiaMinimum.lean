module

public import ThreeBody.SpatialInertiaParabola

/-! # Minimizing the comparison quadratic for a signed time interval -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

/-- Change in the minimum of a quadratic on the unit interval. -/
def trough (a b : ℝ) :=
  if 0 < b ∧ a < 0 ∧ 0 < a+b then -a^2/b else min 0 (2*a+b)

lemma trough_le (a b : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    trough a b ≤ 2*a*s + b*s^2 := by
  have hs₀ := hs.1
  have hs₁ := sub_nonneg.mpr hs.2
  unfold trough
  split
  · next h =>
    rw [div_le_iff₀ h.1]
    linarith only [sq_nonneg (a+b*s)]
  next h =>
    rcases le_or_gt b 0 with hb|hb
    · have hx := mul_nonpos_of_nonpos_of_nonneg hb (mul_nonneg hs₀ hs₁)
      rcases le_total 0 (2*a+b) with ht|ht
      · exact (min_le_left _ _).trans (by linarith only [hx,mul_nonneg ht hs₀])
      exact (min_le_right _ _).trans
        (by linarith only [hx,mul_nonpos_of_nonpos_of_nonneg ht hs₁])
    rcases le_or_gt 0 a with ha|ha
    · exact (min_le_left _ _).trans (by positivity)
    have hn : a+b ≤ 0 := le_of_not_gt fun h' => h ⟨hb,ha,h'⟩
    exact (min_le_right _ _).trans (by
      linarith only [mul_nonpos_of_nonpos_of_nonneg hn hs₁,
        mul_nonneg hb.le (sq_nonneg (1-s))])

lemma trough_attained (a b : ℝ) :
    ∃ s ∈ Icc (0:ℝ) 1, trough a b = 2*a*s + b*s^2 := by
  unfold trough
  split
  · next h =>
    refine ⟨-a/b,⟨div_nonneg (neg_nonneg.mpr h.2.1.le) h.1.le,
      (div_le_iff₀ h.1).mpr (by linarith only [h.2.2])⟩,?_⟩
    have hb := h.1
    field_simp
    ring
  rcases le_total 0 (2*a+b) with ht|ht
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [min_eq_left ht]; ring⟩
  exact ⟨1,⟨zero_le_one,le_rfl⟩,by rw [min_eq_right ht]; ring⟩

lemma time_fraction (ht : t ∈ Icc (min 0 T) (max 0 T)) :
    ∃ s ∈ Icc (0:ℝ) 1, t = s*T := by
  rcases lt_trichotomy 0 T with h|h|h
  · rw [min_eq_left h.le,max_eq_right h.le] at ht
    exact ⟨t/T,⟨div_nonneg ht.1 h.le,(div_le_iff₀ h).mpr (by simpa using ht.2)⟩,
      (div_mul_cancel₀ t h.ne').symm⟩
  · subst T
    simp only [min_self,max_self,mem_Icc] at ht
    exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [mul_zero]; exact le_antisymm ht.2 ht.1⟩
  rw [min_eq_right h.le,max_eq_left h.le] at ht
  exact ⟨t/T,⟨div_nonneg_of_nonpos ht.2 h.le,(div_le_iff_of_neg h).mpr (by simpa using ht.1)⟩,
    (div_mul_cancel₀ t h.ne).symm⟩

def initialFloor (I r e T : ℝ) := I + trough (r*T) (slope e*T^2)

theorem finite_floor (H : Run M e z) (T : ℝ) :
    Floor M e z T (initialFloor (inertia M (z 0)) (radial (z 0)) e T) := by
  intro t ht
  obtain ⟨v,hv,he⟩ := time_fraction ht
  refine le_trans ?_ (signed_parabola H t)
  rw [initialFloor,he]
  linarith only [trough_le (radial (z 0)*T) (slope e*T^2) hv]

end Horizon

end ThreeBody.Space
