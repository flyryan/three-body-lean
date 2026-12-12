module

public import ThreeBody.Area

/-! # Quantitative virial bounds for a finite equal-mass arc -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)

lemma integrate_sign {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (g t) t)
    (hn : ∀ t ∈ Icc a b, g t ≤ 0) : f b ≤ f a := by
  have hc : ContinuousOn f (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hm := mono_closed (g := fun t => -g t) hc.neg
    (fun t ht => (hd t (Ioo_subset_Icc_self ht)).neg)
    (fun t ht => neg_nonneg.mpr (hn t (Ioo_subset_Icc_self ht)))
  exact neg_le_neg_iff.mp (hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)

lemma cube_order {x y : ℝ} (_hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^3 ≤ y^3) : x ≤ y := by
  by_contra! hh
  exact h.not_gt (pow_lt_pow_left₀ hh hy (by decide : (3:ℕ) ≠ 0))

namespace Motion
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {P : Path E} {T : ℝ} (H : Motion equal T P) (U : Unaligned P T)
include H U

lemma inertia_upper {t : ℝ} (ht : t ∈ Ioo 0 T) :
    P.I t ≤ 2*t*P.radial t := by
  obtain ⟨J,V⟩ := H.virial U
  rw [← V.interior _ ht]
  exact H.early V ht

lemma inertia_ratio {a b : ℝ} (ha : 0 < a) (hb : b < T) (hab : a ≤ b) :
    P.I b/b^2 ≤ P.I a/a^2 := by
  have hs : Icc a b ⊆ Ioo 0 T := fun _ h => ⟨ha.trans_le h.1,h.2.trans_lt hb⟩
  have hd (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun t => P.I t / t^2) (2*(P.radial t*t - P.I t)/t^3) t := by
    have hp := (hs ht).1
    convert! (H.inertia_deriv (hs ht)).div ((hasDerivAt_id' t).pow 2)
      (pow_ne_zero 2 hp.ne') using 1
    simp only [Pi.pow_apply]
    norm_num
    field_simp
  apply integrate_sign hab hd
  intro t ht
  have hp := (hs ht).1
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (sub_nonpos.mpr ((le_div_iff₀ hp).mp (H.radial_bound U (hs ht))))) (by positivity)

lemma radial_growth {a b : ℝ} (ha : 0 < a) (hb : b < T) (hab : a ≤ b) :
    P.radial b ≤ b * P.I a / a^2 := by
  have hp := ha.trans_le hab
  apply le_trans (H.radial_bound U ⟨hp,hb⟩)
  have h := H.inertia_ratio U ha hb hab
  field_simp at h ⊢
  linarith

lemma radial_cube {t : ℝ} (ht : t ∈ Ioo 0 T) :
    t ≤ 8*(P.radial t)^3 := by
  obtain ⟨J,V⟩ := H.virial U
  obtain ⟨c,hc,he⟩ := H.speed_sample V le_rfl ht.2.le ht.1
  have hct : c ∈ Ioo 0 T := ⟨hc.1,hc.2.trans ht.2⟩
  rw [H.zero _ hct, V.interior _ ht,V.initial,sub_zero,sub_zero] at he
  have hc1 := H.potential_lower U hct
  have hp := H.radial_pos ht
  have h0 := ht.1
  have hlow : t ≤ 2 * Real.sqrt (P.I c) * P.radial t := by
    have he' : P.radial t = t * equal.V (P.x c) (P.y c) := by linarith only [he]
    rw [he']
    linarith only [mul_le_mul_of_nonneg_left hc1 h0.le]
  have hh : P.I c ≤ 2*t*P.radial t :=
    (H.inertia_upper U hct).trans (mul_le_mul
      (by linarith only [hc.2]) (H.radial_mono hct ht hc.2).le
      (H.radial_pos hct).le (by positivity))
  have hl := pow_le_pow_left₀ ht.1.le hlow 2
  rw [mul_pow,mul_pow,Real.sq_sqrt (H.I_pos hct).le] at hl
  apply le_of_mul_le_mul_left _ h0
  linarith only [hl, mul_le_mul_of_nonneg_right hh (sq_nonneg (P.radial t))]

lemma excess_upper {t : ℝ} (ht : t ∈ Ioo 0 T) :
    P.excess t ≤ P.radial t + P.I t/(T-t) := by
  obtain ⟨J,V⟩ := H.virial U
  have hl := H.lower V U ht (-P.y t) (P.x t)
  rw [norm_neg,add_comm (‖P.y t‖^2),neg_div] at hl
  have he := (P.tensor t).trace_identity (P.x t) (P.y t)
  rw [H.value_self V U ht,V.interior t ht] at he
  unfold Path.excess Path.I
  linarith only [he,hl]

lemma excess_gain {a b k : ℝ} (ha : 0 < a) (hb : b < T) (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, k*equal.V (P.x t) (P.y t) ≤ deriv P.excess t) :
    k*(P.radial b - P.radial a) ≤ P.excess b - P.excess a := by
  have hs : Icc a b ⊆ Ioo 0 T := fun _ h => ⟨ha.trans_le h.1,h.2.trans_lt hb⟩
  have hh := integrate_sign hab
    (fun t ht => ((H.radial_deriv (hs ht)).const_mul k).sub
      (H.excess_deriv U (hs ht)).differentiableAt.hasDerivAt)
    (fun t ht => sub_nonpos.mpr (hd t ht))
  simp only [Pi.sub_apply] at hh
  linarith only [hh]

lemma gain_before {a b : ℝ} (ha : 0 < a) (hb : b < T) (hab : a ≤ b) :
    ((1-P.zeta a)/5)*(P.radial b - P.radial a) ≤ P.excess b := by
  have ha' : a ∈ Ioo 0 T := ⟨ha,hab.trans_lt hb⟩
  have h := H.excess_nonneg U ha'
  apply le_trans _ (sub_le_self (P.excess b) h)
  apply H.excess_gain U ha hb hab
  intro t ht
  have ht' : t ∈ Ioo 0 T := ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
  have hz := H.area_nonincreasing U ha' ht' ht.1
  linarith only [H.area_force U ht',
    mul_le_mul_of_nonneg_right hz (equal.positive (H.reg t ht')).le]

lemma gain_after {a b : ℝ} (ha : 0 < a) (hb : b < T) (hab : a ≤ b)
    (hz : P.zeta a ≤ 1/20) :
    5/4*(P.radial b - P.radial a) ≤ P.excess b := by
  have ha' : a ∈ Ioo 0 T := ⟨ha,hab.trans_lt hb⟩
  apply le_trans _ (sub_le_self (P.excess b) (H.excess_nonneg U ha'))
  apply H.excess_gain U ha hb hab
  intro t ht
  have ht' : t ∈ Ioo 0 T := ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
  have hz' := (H.area_nonincreasing U ha' ht' ht.1).trans hz
  linarith only [H.excess_lower U ht',(H.shape_bounds U ht').2.2.2 hz']

end Motion
end ThreeBody
