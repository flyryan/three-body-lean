module

public import ThreeBody.SpaceShift

/-! # Every ordinary spatial state admits a valid lift -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

lemma roots (X : Bodies E) (h : Sundman.ordinary X) :
    ∃ u v w : U, Q u = X.2.1-X.1 ∧ Q v = X.2.2-X.2.1 ∧ Q w = X.1-X.2.2 ∧
      0 < ‖u‖^2 ∧ 0 < ‖v‖^2 ∧ 0 < ‖w‖^2 := by
  obtain ⟨u,hu⟩ := Q_surjective (X.2.1-X.1)
  obtain ⟨v,hv⟩ := Q_surjective (X.2.2-X.2.1)
  obtain ⟨w,hw⟩ := Q_surjective (X.1-X.2.2)
  refine ⟨u,v,w,hu,hv,hw,?_⟩
  rw [← Q_norm,← Q_norm,← Q_norm,hu,hv,hw,norm_sub_rev X.1]
  rw [Sundman.ordinary,Gaps.regular,gap_sum] at h
  exact h

theorem lift (M : Masses) (X V : Bodies E) (h : Sundman.ordinary X) :
    ∃ p, Valid M (M.energyOf X V) p ∧ 0 < R p ∧ 0 < vol p ∧
      pos M p = centered M X ∧ vel M p = centered M V := by
  obtain ⟨u,v,w,hu,hv,hw,ha,hb,hc⟩ := roots X h
  obtain ⟨x,y,z,hg,hd⟩ := balanced_shift M V (add_pos (add_pos ha hb) hc)
  let p : Phase := ((u,v,w),canon u x,canon v y,canon w z)
  have hp : 0 < vol p := (vol_pos p).mpr ⟨ha,hb,hc⟩
  have hf : fiber p = 0 := by
    simp only [fiber,p,canon_horizontal]
    rfl
  have hpos : pos M p = centered M X := by
    change centered M (0,Q u,-Q w) = _
    rw [hu,hw,anchor]
  have hvel : vel M p = centered M V := by
    change fromP M (P u (canon u x)) (P v (canon v y)) (P w (canon w z)) = _
    rw [canon_P ha,canon_P hb,canon_P hc,hd]
  have he : edgePotential M p = M.binding X := by
    change c₁ M/‖u‖^2 + c₂ M/‖v‖^2 + c₃ M/‖w‖^2 = _
    rw [← Q_norm,← Q_norm,← Q_norm,hu,hv,hw,norm_sub_rev X.1]
    unfold Masses.binding c₁ c₂ c₃
    ring
  refine ⟨p,⟨?_,?_,hf,?_⟩,R_pos hp,hp,hpos,hvel⟩
  · rw [K_ordinary M _ hp hf,hvel,centered_spread,he,Masses.energyOf,sub_self,mul_zero]
  · change Q u + Q v + Q w = 0
    rw [hu,hv,hw]
    abel
  · change B u (canon u x) + B v (canon v y) + B w (canon w z) = 0
    rw [canon_B,canon_B,canon_B]
    exact hg

end ThreeBody.Space
