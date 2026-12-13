module

public import ThreeBody.ShapeEquality

/-! # A common relative velocity rate of either sign -/
@[expose] public section
noncomputable section
open Set Real
open scoped RealInnerProductSpace
namespace ThreeBody.Sundman
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Q V U W : Bodies E} {M : Masses} {F : Gaps} {c d : ℝ}

/-- Positive rates mean contraction, negative rates expansion.
At zero all three bodies have the same velocity. -/
def Radial (Q V : Bodies E) (c : ℝ) : Prop :=
  leftGap V = (-c) • leftGap Q ∧ rightGap V = (-c) • rightGap Q

namespace Radial

theorem kinetic (h : Radial Q V c) (M : Masses) :
    M.spread V = c^2*M.spread Q := contracts.kinetic M h.1 h.2

theorem inward (h : Radial Q V c) (M : Masses) :
    M.inward Q V = c*M.spread Q := by
  obtain ⟨h₁,h₂⟩ := h
  have h₃ : V.2.2-V.1 = (-c) • (Q.2.2-Q.1) := by
    rw [←gap_sum,←gap_sum,h₁,h₂,smul_add]
  unfold leftGap at h₁
  unfold rightGap at h₂
  simp only [Masses.spread,Masses.inward,Masses.relative,h₁,h₂,h₃,real_inner_smul_right]
  ring

theorem rate_eq (h : Radial Q V c) (hi : 0 < M.spread Q) : rate M Q V = c := by
  rw [rate,h.inward, mul_div_cancel_right₀ _ hi.ne']

theorem projected (h : Radial Q V c) (F : Gaps) :
    (F.project V).1 = (-c) • (F.project Q).1 ∧
    (F.project V).2 = (-c) • (F.project Q).2 := by
  simp only [Gaps.project,h.1,h.2,Gaps.x,Gaps.y]
  constructor <;> module

theorem unique (h : Radial Q V c) (g : Radial Q U c) (hb : M.center V = M.center U) :
    V = U := by
  obtain ⟨F,_⟩ := M.exists_euler
  exact M.restore_eq F hb (by simp only [Gaps.project,h.1,h.2,g.1,g.2])

theorem signs (h : Radial Q V c) (g : Radial Q U d) (hi : 0 < M.spread Q)
    (he : M.energyOf Q V = M.energyOf Q U) : c = d ∨ c = -d := by
  rw [Masses.energyOf,Masses.energyOf,h.kinetic,g.kinetic] at he
  have hh : c^2 = d^2 := mul_right_cancel₀ hi.ne' (by linarith only [he])
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hh

theorem two (h : Radial Q V c) (g : Radial Q U d) {e : ℝ} (k : Radial Q W e)
    (hi : 0 < M.spread Q) (hu : M.center V = M.center U) (hw : M.center V = M.center W)
    (he : M.energyOf Q V = M.energyOf Q U) (hf : M.energyOf Q V = M.energyOf Q W)
    (hne : U ≠ W) : V = U ∨ V = W := by
  rcases h.signs g hi he with rfl | hd
  · exact Or.inl (h.unique g hu)
  rcases h.signs k hi hf with rfl | hk
  · exact Or.inr (h.unique k hw)
  have hh : d = e := by linarith only [hd,hk]
  exact False.elim (hne (g.unique (hh.symm ▸ k) (hu.symm.trans hw)))

theorem of_equality (hi : 0 < M.spread Q)
    (h : M.spread Q*M.spread V ≤ (M.inward Q V)^2) :
    Radial Q V (rate M Q V) := by
  have hz : M.spread (rate M Q V • Q + V) ≤ 0 := by
    rw [residual,rate]
    field_simp
    linarith only [h]
  obtain ⟨hl,hr⟩ := vanishing hz
  simp only [leftGap,rightGap,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd] at hl hr
  constructor
  · unfold leftGap
    linear_combination (norm := module) hl
  unfold rightGap
  linear_combination (norm := module) hr

theorem of_rest (h : M.spread V ≤ 0) : Radial Q V 0 := by
  simpa [Radial] using vanishing h

end Radial
end ThreeBody.Sundman
