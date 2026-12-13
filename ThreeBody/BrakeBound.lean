module

public import ThreeBody.BrakeInverse

/-! # A position bound that stays finite at singular endpoints -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

lemma subtract_columns (F : Gaps) (Q V : Bodies E) :
    F.project (Q-V) = F.project Q-F.project V := by
  apply Prod.ext <;> simp only [Gaps.project,Gaps.x,Gaps.y,leftGap,rightGap,Prod.fst_sub,
    Prod.snd_sub] <;> module

lemma Drop.fixed_center (H : Drop M T q v) (ht : t ∈ Icc 0 T) :
    M.center (q t) = M.center (q 0) := by
  have hd (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt (fun u => M.center (q u)) 0 s := by
    have hh := M.center_deriv (H.speed s hs)
    rwa [H.stationary hs] at hh
  exact constant_of_has_deriv_right_zero (f := fun u => M.center (q u))
    (a := 0) (b := T) (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ht

lemma Drop.center_difference (H : Drop M T q v) {a b : ℝ} (ha : a ∈ Icc 0 T)
    (hb : b ∈ Icc 0 T) : M.center (q b-q a) = 0 := by
  have hi : M.center (q b-q a) = M.center (q b)-M.center (q a) := by
    simp only [Masses.center,Prod.fst_sub,Prod.snd_sub];module
  rw [hi,H.fixed_center hb,H.fixed_center ha,sub_self]

lemma Contact.spending (H : Contact M T q v) (h : M.Represents F) (ht : t ∈ Ico 0 T) :
    (massColumns F q v).spent F.frame 0 t ∈ Icc 0 (M.binding (q 0)*t) := by
  let P := massColumns F q v
  have G := H.arc h
  have hs : P.spent F.frame 0 0 = 0 := by
    rw [Euler.Path.spent,(H.column_rest F).radial,mul_zero,sub_zero]
  refine ⟨?_,?_⟩
  · rcases ht.1.eq_or_lt with he|he
    · rw [← he,hs]
    have h₀ := G.chord le_rfl ht.2 he
    rw [hs,sub_zero,sub_zero] at h₀
    exact nonneg_of_mul_nonneg_right
      ((add_nonneg (sq_nonneg _) (sq_nonneg _)).trans h₀) (mul_pos (by norm_num) he)
  have hp := G.nonpos ht (P.x t) (P.y t)
  rw [G.radial_form ht] at hp
  rw [Path.spent,H.initial_energy h]
  linarith only [hp]

theorem Contact.displacement (H : Contact M T q v) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b < T) :
    leastMass M * ‖q b-q a‖^2 ≤ 2*(b-a)*(M.binding (q 0)*b) := by
  obtain ⟨F,h⟩ := M.exists_euler
  obtain ⟨u,hu,K⟩ := H.before ⟨ha.trans hab.le,hb⟩
  have hi := speed_lower M (K.center_difference (a := a) (b := b) ⟨ha,hab.le.trans hu.2⟩ hu)
  rw [M.spread_eq h,subtract_columns] at hi
  apply hi.trans
  apply ((H.arc h).chord ha hb hab).trans
  exact mul_le_mul_of_nonneg_left
    ((sub_le_self _ (H.spending h ⟨ha,hab.trans hb⟩).1).trans (H.spending h ⟨ha.trans hab.le,hb⟩).2)
    (mul_nonneg (by norm_num) (sub_nonneg.mpr hab.le))

end ThreeBody.Release
