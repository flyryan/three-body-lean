module

public import ThreeBody.SpaceData

/-! # The Hopf quadratic form and its adjoint -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

lemma dot3 (x y : E) : ⟪x,y⟫ = x 0*y 0 + x 1*y 1 + x 2*y 2 := by
  rw [PiLp.inner_apply,Fin.sum_univ_three]
  simp
  ring

lemma dot4 (u v : U) : ⟪u,v⟫ = u 0*v 0 + u 1*v 1 + u 2*v 2 + u 3*v 3 := by
  rw [PiLp.inner_apply,Fin.sum_univ_four]
  simp
  ring

lemma norm3 (x : E) : ‖x‖^2 = x 0^2 + x 1^2 + x 2^2 := by
  rw [← real_inner_self_eq_norm_sq,dot3]
  ring

lemma norm4 (u : U) : ‖u‖^2 = u 0^2 + u 1^2 + u 2^2 + u 3^2 := by
  rw [← real_inner_self_eq_norm_sq,dot4]
  ring

lemma L_comm (u v : U) : L u v = L v u := by
  ext i
  fin_cases i <;> simp [L] <;> ring

lemma L_add (u v w : U) : L (u+v) w = L u w + L v w := by
  ext i
  fin_cases i <;> simp [L] <;> ring

lemma L_smul (c : ℝ) (u v : U) : L (c • u) v = c • L u v := by
  ext i
  fin_cases i <;> simp [L] <;> ring

lemma L_add_right (u v w : U) : L u (v+w) = L u v + L u w := by
  rw [L_comm,L_add,L_comm v,L_comm w]

lemma L_smul_right (c : ℝ) (u v : U) : L u (c • v) = c • L u v := by
  rw [L_comm,L_smul,L_comm v]

lemma adjoint (u v : U) (x : E) : ⟪L u v,x⟫ = ⟪v,Lt u x⟫ := by
  simp [dot3,dot4,L,Lt]
  ring

lemma LLt (u : U) (x : E) : L u (Lt u x) = ‖u‖^2 • x := by
  ext i
  fin_cases i <;> simp [L,Lt,norm4] <;> ring

lemma LtL (u v : U) : Lt u (L u v) = ‖u‖^2 • v - ⟪J u,v⟫ • J u := by
  ext i
  fin_cases i <;> simp [Lt,L,J,dot4,norm4] <;> ring

lemma Q_norm (u : U) : ‖Q u‖ = ‖u‖^2 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).mp
  simp [norm3,norm4,Q,L]
  ring

end ThreeBody.Space
