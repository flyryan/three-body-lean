module

public import ThreeBody.PairAxes

/-! # Resolving the two relative velocities using zero angular momentum -/
@[expose] public section
noncomputable section
open Set
open scoped RealInnerProductSpace
namespace ThreeBody.Axis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {Q V : Bodies E}

def Still (k : ℝ) (a b v w : E) :=
  ∀ u z, k*(⟪a,u⟫*⟪v,z⟫-⟪v,u⟫*⟪a,z⟫)+⟪b,u⟫*⟪w,z⟫-⟪w,u⟫*⟪b,z⟫ = 0

theorem weighted (h : ∀ u z, M.angular Q V u z = 0) :
    Still (mass M) (x Q) (y M Q) (x V) (y M V) := by
  intro u z
  have hv := h u z
  have h₁ := M.h₁
  have ht := M.total_pos
  simp only [Masses.angular,Masses.relative,components,Real.inner_apply] at hv
  simp only [mass,y,x,rightGap,inner_sub_left,real_inner_smul_left]
  field_simp at hv ⊢
  unfold Masses.total
  linear_combination (M.m₂+M.m₃) * hv

theorem resolution {a b v w : E} {k : ℝ} (hk : 0 < k) (h : 0 < area2 a b)
    (hs : Still k a b v w) :
    ∃ A B C : ℝ, v = A • a + B • b ∧ w = (k*B) • a + C • b := by
  let P : Euler.Path E := ⟨fun _ => a,fun _ => b,fun _ => v,fun _ => w⟩
  let l := P.left 0
  let r := P.right 0
  have hh : 0 < P.detGram 0 := h
  have hu : ⟪a,l⟫ = 1 ∧ ⟪b,l⟫ = 0 ∧ ⟪a,r⟫ = 0 ∧ ⟪b,r⟫ = 1 := P.dual hh
  obtain ⟨ha,hb,hc,hd⟩ := hu
  have ht := hs l r
  rw [ha,hb,hc,hd] at ht
  have hw : ⟪w,l⟫ = k*⟪v,r⟫ := by linarith only [ht]
  refine ⟨⟪v,l⟫,⟪v,r⟫,⟪w,r⟫,?_,?_⟩
  · apply ext_inner_right ℝ
    intro z
    have hz := hs l z
    rw [ha,hb,hw] at hz
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    apply mul_left_cancel₀ hk.ne'
    linarith only [hz]
  apply ext_inner_right ℝ
  intro z
  have hz := hs r z
  rw [hc,hd] at hz
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  linarith only [hz]

theorem resolved (hq : triangle Q) (h : ∀ u z, M.angular Q V u z = 0) :
    ∃ A B C : ℝ, x V = A • x Q + B • y M Q ∧
      y M V = (mass M * B) • x Q + C • y M Q :=
  resolution (mass_pos M) (positive M hq) (weighted h)

end ThreeBody.Axis
