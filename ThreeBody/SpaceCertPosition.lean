module

public import ThreeBody.SpaceCertBracket

/-! # Lipschitz control of the centered quadratic position map, including contact -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

lemma weighted_norm (M : Masses) (x : Bodies E) : ‖M.center x‖ ≤ ‖x‖ := by
  have h1 := mul_le_mul_of_nonneg_left (norm_fst_le x) M.h₁.le
  have h2 := mul_le_mul_of_nonneg_left ((norm_fst_le x.2).trans (norm_snd_le x)) M.h₂.le
  have h3 := mul_le_mul_of_nonneg_left ((norm_snd_le x.2).trans (norm_snd_le x)) M.h₃.le
  rw [Masses.center,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr M.total_pos),
    inv_mul_le_iff₀ M.total_pos]
  refine (norm_add_le _ _).trans
    ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos M.h₁, abs_of_pos M.h₂,
    abs_of_pos M.h₃,Masses.total]
  linarith only [h1,h2,h3]

lemma centered_difference (M : Masses) (x y : Bodies E) :
    ‖centered M x - centered M y‖ ≤ 2 * ‖x-y‖ := by
  have h : M.center (x-y) = M.center x - M.center y := by
    simp only [Masses.center,Prod.fst_sub,Prod.snd_sub]
    module
  rw [centered,centered,sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans ?_
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,← h,max_self]
  have hn := weighted_norm M (x-y)
  rw [two_mul]
  exact add_le_add le_rfl hn

lemma Q_difference {x y : U} {b d : ℝ} (hx : ‖x‖ ≤ b) (hy : ‖y‖ ≤ b)
    (hd : ‖x-y‖ ≤ d) : ‖Q x - Q y‖ ≤ 2*b*d := by
  have he : Q x - Q y = L x (x-y) + L (x-y) y := by
    change Lmap x x - Lmap y y = Lmap x (x-y) + Lmap (x-y) y
    rw [map_sub,map_sub,sub_apply]
    abel
  rw [he]
  have h1 := (L_contract x (x-y)).trans (mul_le_mul hx hd (norm_nonneg _)
    ((norm_nonneg _).trans hx))
  have h2 := (L_contract (x-y) y).trans (mul_le_mul hd hy (norm_nonneg _)
    ((norm_nonneg _).trans hd))
  exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

lemma pos_difference (M : Masses) {p q : Phase} {b d : ℝ}
    (hp : ‖p‖ ≤ b) (hq : ‖q‖ ≤ b) (hd : ‖p-q‖ ≤ d) :
    ‖pos M p - pos M q‖ ≤ 4*b*d := by
  have h1 (w : Phase) : ‖w.1.1‖ ≤ ‖w‖ :=
    (norm_fst_le w.1).trans (norm_fst_le _)
  have h3 (w : Phase) : ‖w.1.2.2‖ ≤ ‖w‖ :=
    ((norm_snd_le w.1.2).trans (norm_snd_le w.1)).trans (norm_fst_le _)
  have f := Q_difference ((h1 p).trans hp) ((h1 q).trans hq) ((h1 (p-q)).trans hd)
  have g := Q_difference ((h3 p).trans hp) ((h3 q).trans hq) ((h3 (p-q)).trans hd)
  have h : ‖((0:E),Q p.1.1,-Q p.1.2.2) - ((0:E),Q q.1.1,-Q q.1.2.2)‖ ≤ 2*b*d := by
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,
      neg_sub_neg,norm_sub_rev (Q q.1.2.2),max_le_iff]
    exact ⟨(norm_nonneg _).trans f,f,g⟩
  exact ((centered_difference M _ _).trans
    (mul_le_mul_of_nonneg_left h (by norm_num))).trans_eq (by ring)

end ThreeBody.Space
