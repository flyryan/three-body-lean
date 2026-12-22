import TriangleFormMatrix

/-! The Hessian determinant is positive at every noncollinear physical point, even at zero energy. -/
namespace Three.TriangleForm
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial Symmetry
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {P : Ideal Phase} {r : Snapshot} {q : Poly ℝ}


structure HasPoint (m : Data) (P : Ideal Phase) : Prop where
  ex : ∃ r, m.Valid r ∧ area r ≠ 0 ∧ P ≤ RingHom.ker (observe (relative r))

def determinant (m : Data) :=
  delta m.c11 m.c12 m.c22 (Xcol ⋆₃ Xcol) (Ycol ⋆₃ Ycol) (Xcol ⋆₃ Ycol)

theorem real_pos (m : Data) {x y : V ℝ} (a : x ×₃ y ≠ 0) :
    0 < delta (m.m₁⁻¹+m.m₂⁻¹) m.m₂⁻¹ (m.m₂⁻¹+m.m₃⁻¹) (x ⋆₃ x) (y ⋆₃ y) (x ⋆₃ y) := by
  have d : 0 < x ⋆₃ x * (y ⋆₃ y) - (x ⋆₃ y)*(x ⋆₃ y) := by
    rw [←sq,←cross_sq]
    exact norm_positive a
  have e : x ≠ 0 := by rintro rfl;exact a (zero_cross _)
  have u (z : V ℝ) : 0 ≤ z ⋆₃ z := by
    by_cases t : z = 0
    · rw [t,zero_dot]
    exact (norm_positive t).le
  rw [factor]
  refine mul_pos (mul_pos ?_ d) ?_
  · convert m.det_pos using 1
    unfold det
    ring
  have c := add_pos_of_nonneg_of_pos
    (add_nonneg (mul_nonneg (inv_pos.mpr m.h₁).le (u y))
      (mul_nonneg (inv_pos.mpr m.h₂).le (u (x+y))))
    (mul_pos (inv_pos.mpr m.h₃) (norm_positive e))
  rw [add_dot,dot_add,dot_add,dot_comm y x] at c
  linarith

theorem outside (w : HasPoint m P) : determinant m ∉ P := by
  obtain ⟨z,t,a,b⟩ := w.ex
  intro d
  have u := RingHom.mem_ker.mp (b d)
  obtain ⟨e,g⟩ := Tilt.read_pair t
  simp only [determinant,delta,disc,c11,c12,c22,map_add,map_neg,map_sub,map_mul,map_ofNat,
    map_pow,read_scalar t,map_dot,e,g] at u
  exact (real_pos m a).ne' u

end
end Three.TriangleForm
