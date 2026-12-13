module

public import ThreeBody.SpaceTorque

/-! # Reversing the three lifted momenta -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

def rev : Phase →L[ℝ] Phase := LinearMap.toContinuousLinearMap {
  toFun := fun p => (p.1,-p.2)
  map_add' := by intro p q; simp [add_comm]
  map_smul' := by intro k p; simp [Prod.smul_mk] }

lemma rev_apply (p : Phase) : rev p = (p.1,-p.2) := rfl
lemma rev_smul (k : ℝ) (p : Phase) : rev (k • p) = k • rev p := map_smul rev k p
lemma rev_rev (p : Phase) : rev (rev p) = p := by rw [rev_apply,rev_apply,neg_neg]
lemma R_rev (p : Phase) : R (rev p) = R p := rfl
lemma vol_rev (p : Phase) : vol (rev p) = vol p := rfl
lemma pos_rev (M : Masses) (p : Phase) : pos M (rev p) = pos M p := rfl

lemma B_neg (u w : U) : B u (-w) = -B u w := by
  have h : L u (-w) = -L u w := map_neg (Lmap u) w
  rw [B,h,smul_neg,B]

lemma P_neg (u w : U) : P u (-w) = -P u w := by rw [P,B_neg,smul_neg,P]

lemma vel_rev (M : Masses) (p : Phase) : vel M (rev p) = -vel M p := by
  simp only [vel,fromP,P₁,P₂,P₃,rev_apply,Prod.fst_neg,Prod.snd_neg,P_neg,
    Prod.ext_iff]
  exact ⟨by module,by module,by module⟩

lemma b₁_rev (p : Phase) : b₁ (rev p) = -b₁ p := B_neg _ _
lemma d₁_rev (M : Masses) (p : Phase) : d₁ M (rev p) = d₁ M p := by
  simp only [d₁,rev_apply,Prod.fst_neg,norm_neg]
lemma r₁_rev (p : Phase) : r₁ (rev p) = r₁ p := rfl

lemma b₂_rev (p : Phase) : b₂ (rev p) = -b₂ p := B_neg _ _
lemma d₂_rev (M : Masses) (p : Phase) : d₂ M (rev p) = d₂ M p := by
  simp only [d₂,rev_apply,Prod.fst_neg,Prod.snd_neg,norm_neg]
lemma r₂_rev (p : Phase) : r₂ (rev p) = r₂ p := rfl

lemma b₃_rev (p : Phase) : b₃ (rev p) = -b₃ p := B_neg _ _
lemma d₃_rev (M : Masses) (p : Phase) : d₃ M (rev p) = d₃ M p := by
  simp only [d₃,rev_apply,Prod.snd_neg,norm_neg]
lemma r₃_rev (p : Phase) : r₃ (rev p) = r₃ p := rfl

lemma K_rev (M : Masses) (e : ℝ) (p : Phase) : K M e (rev p) = K M e p := by
  simp only [K,r₁_rev,r₂_rev,r₃_rev,d₁_rev,d₂_rev,d₃_rev,b₁_rev,b₂_rev,b₃_rev,
    inner_neg_left,inner_neg_right,neg_neg,vol_rev]

theorem Valid.rev (H : Valid M e p) : Valid M e (Space.rev p) := by
  refine ⟨(K_rev _ _ _).trans H.energy,H.closed,?_,?_⟩
  · have h : fiber (Space.rev p) = -fiber p := by
      simp only [fiber,rev_apply,Prod.fst_neg,Prod.snd_neg,inner_neg_right]
      rfl
    rw [h,H.horizontal,neg_zero]
  · rw [gauge,b₁_rev,b₂_rev,b₃_rev,← neg_add,← neg_add,show b₁ p + b₂ p + b₃ p = 0 from
      H.balanced,neg_zero]

end ThreeBody.Space
