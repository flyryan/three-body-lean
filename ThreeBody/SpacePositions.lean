module

public import ThreeBody.SpaceRadii

/-! # Centering a closed triangle and excluding total collapse -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

lemma mass_center (M : Masses) (q : Bodies E) :
    M.total • M.center q = M.m₁ • q.1 + M.m₂ • q.2.1 + M.m₃ • q.2.2 := by
  rw [Masses.center,smul_inv_smul₀ M.total_pos.ne']

lemma center_zero (M : Masses) (q : Bodies E) : M.center (centered M q) = 0 := by
  have h := mass_center M q
  unfold Masses.total at h
  change M.total⁻¹ • (M.m₁ • (q.1 - M.center q) + M.m₂ • (q.2.1 - M.center q) +
    M.m₃ • (q.2.2 - M.center q)) = 0
  rw [smul_sub,smul_sub,smul_sub,sub_add_sub_comm,sub_add_sub_comm,← h]
  module

lemma Valid.center (_H : Valid M e p) : M.center (pos M p) = 0 :=
  center_zero _ _

lemma centered_edges (M : Masses) (q : Bodies E) :
    leftGap (centered M q) = leftGap q ∧ rightGap (centered M q) = rightGap q ∧
    (centered M q).1 - (centered M q).2.2 = q.1 - q.2.2 := by
  simp only [leftGap,rightGap,centered,Prod.fst_sub,Prod.snd_sub,sub_sub_sub_cancel_right]
  exact ⟨trivial,trivial,trivial⟩

lemma Valid.edges (H : Valid M e p) :
    leftGap (pos M p) = Q p.1.1 ∧ rightGap (pos M p) = Q p.1.2.1 ∧
    (pos M p).1 - (pos M p).2.2 = Q p.1.2.2 := by
  have h := centered_edges M (0,Q p.1.1,-Q p.1.2.2)
  refine ⟨h.1.trans (sub_zero _),h.2.1.trans ?_,h.2.2.trans ?_⟩
  · have hc := H.closed
    rw [closure,← eq_neg_iff_add_eq_zero] at hc
    change -Q p.1.2.2 - Q p.1.1 = Q p.1.2.1
    rw [← hc]
    abel
  · exact zero_sub _ |>.trans (neg_neg _)

lemma Valid.back (H : Valid M e p) : (pos M p).2.2 - (pos M p).1 = -Q p.1.2.2 := by
  rw [← H.edges.2.2,neg_sub]

theorem Valid.ordinary (H : Valid M e p) :
    Sundman.ordinary (pos M p) ↔ 0 < vol p := by
  rw [Sundman.ordinary,Gaps.regular,gap_sum,H.edges.1,H.edges.2.1,H.back,norm_neg,
    Q_norm,Q_norm,Q_norm,vol_pos]
  rfl

theorem Valid.spread (H : Valid M e p) (hp : 0 < R p) :
    0 < M.spread (pos M p) := by
  unfold Masses.spread Masses.relative
  have ha := H.edges.1
  have hb := H.edges.2.1
  unfold leftGap at ha
  unfold rightGap at hb
  simp only [real_inner_self_eq_norm_sq,ha,hb,
    H.back,norm_neg,Q_norm]
  have h₁ := M.h₁
  have h₂ := M.h₂
  have h₃ := M.h₃
  have ht := M.total_pos
  unfold R r₁ r₂ r₃ at hp
  by_cases h : p.1.1 = 0
  · by_cases g : p.1.2.1 = 0
    · have f : p.1.2.2 ≠ 0 := by intro hf; simp [h,g,hf] at hp
      positivity
    positivity
  positivity

end ThreeBody.Space
