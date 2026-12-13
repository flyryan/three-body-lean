module

public import ThreeBody.SpaceLift

/-! # The centered mass pairing as a sum over edges -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

def radial (p : Phase) :=
  (⟪p.1.1,p.2.1⟫ + ⟪p.1.2.1,p.2.2.1⟫ + ⟪p.1.2.2,p.2.2.2⟫)/2

lemma radial_continuous : Continuous radial := by
  unfold radial
  fun_prop

section
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma relative_symm (M : Masses) (q v : Bodies F) : M.relative q v = M.relative v q := by
  rw [Masses.relative,Masses.relative,
    real_inner_comm (v.2.1-v.1),real_inner_comm (v.2.2-v.2.1),real_inner_comm (v.2.2-v.1)]

lemma pair_edges (M : Masses) (q v : Bodies F) (x y z : F)
    (h₁ : M.m₁ • v.1 = z-x) (h₂ : M.m₂ • v.2.1 = x-y) (h₃ : M.m₃ • v.2.2 = y-z) :
    M.relative q v = ⟪q.2.1-q.1,x⟫ + ⟪q.2.2-q.2.1,y⟫ + ⟪q.1-q.2.2,z⟫ := by
  have h : M.relative q v =
      ⟪q.1,M.m₁ • v.1⟫ + ⟪q.2.1,M.m₂ • v.2.1⟫ + ⟪q.2.2,M.m₃ • v.2.2⟫ -
      ⟪M.m₁ • q.1 + M.m₂ • q.2.1 + M.m₃ • q.2.2,
        M.m₁ • v.1 + M.m₂ • v.2.1 + M.m₃ • v.2.2⟫ / M.total := by
    simp only [Masses.relative,inner_sub_left,inner_sub_right,inner_add_right,
      inner_add_left,real_inner_smul_left,real_inner_smul_right]
    have ht := M.total_pos
    field_simp
    unfold Masses.total
    ring
  rw [h,h₁,h₂,h₃,show z-x+(x-y)+(y-z) = 0 by abel,inner_zero_right,zero_div,sub_zero]
  simp only [inner_sub_right,inner_sub_left]
  ring

end

lemma relative_edges (M : Masses) (p : Phase) :
    M.relative (pos M p) (vel M p) =
      ⟪leftGap (pos M p),P₁ p⟫ + ⟪rightGap (pos M p),P₂ p⟫ +
      ⟪(pos M p).1-(pos M p).2.2,P₃ p⟫ :=
  pair_edges M _ _ _ _ _ (momentum₁ M p) (momentum₂ M p) (momentum₃ M p)

lemma radial_edge {u w : U} (hu : 0 < ‖u‖^2) (hw : ⟪J u,w⟫ = 0) :
    ⟪Q u,P u w⟫ = ⟪u,w⟫/2 := by
  conv_rhs => rw [canonical hu hw,real_inner_smul_right,← adjoint]
  unfold Q
  ring

theorem Valid.radial_eq (H : Valid M e p) (hv : 0 < vol p) :
    M.relative (pos M p) (vel M p) = radial p := by
  have ⟨a,b,c⟩ := (vol_pos p).mp hv
  have h₁ : ⟪J p.1.1,p.2.1⟫ = 0 := congrArg Prod.fst H.horizontal
  have h₂ : ⟪J p.1.2.1,p.2.2.1⟫ = 0 := congrArg (fun x : Bodies ℝ => x.2.1) H.horizontal
  have h₃ : ⟪J p.1.2.2,p.2.2.2⟫ = 0 := congrArg (fun x : Bodies ℝ => x.2.2) H.horizontal
  rw [relative_edges,H.edges.1,H.edges.2.1,H.edges.2.2,P₁,P₂,P₃,
    radial_edge a h₁,radial_edge b h₂,radial_edge c h₃,radial]
  ring

end ThreeBody.Space
