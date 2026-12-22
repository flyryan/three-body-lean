module

public import SideLaw.Frame

/-! # Four vectors in three dimensions -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Space.Congruence

open ThreeBody.Release
open Sides
open Tidal.Ejection.Frame (send)
variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {R : E ≃ₗᵢ[ℝ] E} {x y z u v w : E} {t e : ℝ}

abbrev Weights := Fin 4 → ℝ

def mix (P V : Triple3) (l : Weights) : E := ∑ i, l i • vectors P V i

/-- Every four vectors in physical space satisfy a nontrivial real relation. -/
lemma relation (P V : Triple3) : ∃ l : Weights, mix P V l = 0 ∧ ∃ i, l i ≠ 0 := by
  have hh : ¬ LinearIndependent ℝ (vectors P V) := by
    intro hi
    have := hi.fintype_card_le_finrank
    change Fintype.card (Fin 4) ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) at this
    simp at this
  rw [Fintype.linearIndependent_iff] at hh
  push Not at hh
  exact hh

def coefficient (l : Weights) (j : Fin 4) := ∑ i, l i * entry i j 1

lemma factor (i j : Fin 4) (t : ℝ) : entry i j t = entry i j 1 * t := by
  unfold entry
  split_ifs <;> ring

lemma one_difference (h : rows P V = rows Q W) (l : Weights) (j : Fin 4) :
    ⟪mix P V l,vectors P V j⟫ - ⟪mix Q W l,vectors Q W j⟫ =
      coefficient l j * half P V Q W := by
  simp only [mix,sum_inner,real_inner_smul_left,← Finset.sum_sub_distrib,← mul_sub,
    difference h,coefficient,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [factor i j (half P V Q W),mul_assoc]

def slope (l : Weights) := ∑ j, l j * coefficient l j

theorem square_difference (h : rows P V = rows Q W) (l : Weights) :
    ‖mix P V l‖^2 - ‖mix Q W l‖^2 = slope l * half P V Q W := by
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  conv_lhs =>
    congr
    · rhs; unfold mix
    · rhs; unfold mix
  simp only [inner_sum,real_inner_smul_right,← Finset.sum_sub_distrib,← mul_sub,
    one_difference h,slope,Finset.sum_mul,mul_assoc]

/-- The coefficient matrix of the free scalar is invertible. -/
lemma trivial (l : Weights) (h : ∀ j, coefficient l j = 0) : ∀ i, l i = 0 := by
  have hc := And.intro (h 0) (And.intro (h 1) (And.intro (h 2) (h 3)))
  simp [coefficient,entry] at hc
  intro i
  fin_cases i <;> simp_all

theorem unique_relation (h : rows P V = rows Q W) (hd : skew P V ≠ skew Q W)
    (l : Weights) (hp : mix P V l = 0) (hq : mix Q W l = 0) : ∀ i, l i = 0 := by
  apply trivial
  intro j
  have h0 : half P V Q W ≠ 0 := div_ne_zero (sub_ne_zero.mpr hd) (by norm_num)
  have he := one_difference h l j
  rw [hp,hq,inner_zero_left,inner_zero_left,sub_self] at he
  exact (mul_eq_zero.mp he.symm).resolve_right h0

variable {S Z : Triple3}

/-- A strict intermediate value of the free scalar would require four
linearly independent vectors. This is where dimension three enters. -/
theorem no_middle (h : rows P V = rows Q W) (k : rows Q W = rows S Z)
    (h₁ : skew P V < skew Q W) (h₂ : skew Q W < skew S Z) : False := by
  obtain ⟨l,hq,i,hi⟩ := relation Q W
  have hleft := square_difference h l
  have hright := square_difference k l
  rw [hq,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] at hleft
  rw [hq,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_sub] at hright
  have hn : half P V Q W < 0 := by unfold half; linarith
  have hm : half Q W S Z < 0 := by unfold half; linarith
  have hz : slope l = 0 := by
    rcases lt_trichotomy (slope l) 0 with hn'|he|hp'
    · have ht := mul_pos_of_neg_of_neg hn' hm
      linarith only [ht,hright,sq_nonneg ‖mix S Z l‖]
    · exact he
    have ht := mul_neg_of_pos_of_neg hp' hn
    linarith only [ht,hleft,sq_nonneg ‖mix P V l‖]
  rw [hz,zero_mul,sq_eq_zero_iff,norm_eq_zero] at hleft
  exact hi (unique_relation h h₁.ne l hleft hq i)

/-- Among three spatial realizations of the same nine scalars, two have
identical Gram matrices. No independence or triangle inequalities are needed. -/
theorem two (h : rows P V = rows Q W) (k : rows Q W = rows S Z) :
    skew P V = skew Q W ∨ skew Q W = skew S Z ∨ skew P V = skew S Z := by
  have hk := h.trans k
  by_contra! hn
  obtain ⟨hu,hv,hw⟩ := hn
  rcases hu.lt_or_gt with ha|hb <;> rcases hv.lt_or_gt with hc|hd
  · exact no_middle h k ha hc
  · rcases hw.lt_or_gt with he|hf
    · exact no_middle hk k.symm he hd
    exact no_middle hk.symm h hf ha
  · rcases hw.lt_or_gt with he|hf
    · exact no_middle h.symm hk hb he
    exact no_middle k hk.symm hc hf
  exact no_middle k.symm h.symm hd hb

end ThreeBody.Space.Congruence
