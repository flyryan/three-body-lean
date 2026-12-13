module

public import ThreeBody.SpaceLinear

/-! # Clifford identities for one spatial edge -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

lemma J_perp (u : U) : ⟪J u,u⟫ = 0 := by
  simp [J,dot4]
  ring

lemma J_skew (u v : U) : ⟪J u,v⟫ = -⟪J v,u⟫ := by
  simp [J,dot4]
  ring

lemma J_kernel (u : U) : L u (J u) = 0 := by
  ext i
  fin_cases i <;> simp [J,L] <;> ring

lemma J_swap (u v : U) : L u (J v) = -L v (J u) := by
  ext i
  fin_cases i <;> simp [J,L] <;> ring

lemma Lt_J (u : U) (x : E) : ⟪J u,Lt u x⟫ = 0 := by
  rw [← adjoint,J_kernel,inner_zero_left]

lemma Lt_Q (u : U) : Lt u (Q u) = ‖u‖^2 • u := by
  rw [Q,LtL,J_perp,zero_smul,sub_zero]

lemma Lt_norm (u : U) (x : E) : ‖Lt u x‖^2 = ‖u‖^2 * ‖x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← adjoint,LLt,real_inner_smul_left,real_inner_self_eq_norm_sq]

lemma Lt_pair (u : U) (x y : E) :
    Lt (Lt u x) y + Lt (Lt u y) x = (2*⟪x,y⟫) • u := by
  ext i
  fin_cases i <;> simp [Lt,dot3] <;> ring

lemma Lt_twice (u : U) (x : E) : Lt (Lt u x) x = ‖x‖^2 • u := by
  ext i
  fin_cases i <;> simp [Lt,norm3] <;> ring

lemma L_pair (u v : U) (x : E) :
    L u (Lt v x) + L v (Lt u x) = (2*⟪u,v⟫) • x := by
  ext i
  fin_cases i <;> simp [L,Lt,dot4] <;> ring

lemma canonical {u w : U} (hu : 0 < ‖u‖^2) (hw : ⟪J u,w⟫ = 0) :
    w = (2:ℝ) • Lt u (P u w) := by
  rw [P,B,Lt_smul_right,Lt_smul_right,LtL,hw,zero_smul,sub_zero]
  have hn := sq_pos_iff.mp hu
  match_scalars
  field_simp

lemma norm_horizontal {u w : U} (hu : 0 < ‖u‖^2) (hw : ⟪J u,w⟫ = 0) :
    ‖w‖^2 = 4 * ‖u‖^2 * ‖P u w‖^2 := by
  conv_lhs => rw [canonical hu hw,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Lt_norm]
  ring

lemma B_recover (u w : U) : ‖u‖^2 • P u w = B u w := by
  by_cases h : u = 0
  · subst u
    have he : L 0 w = 0 := by
      change Lmap 0 w = 0
      simp
    simp [B,he]
  rw [P,smul_inv_smul₀ (by positivity)]

end ThreeBody.Space
