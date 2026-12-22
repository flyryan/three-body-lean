import TriangleFormShifts

/-! Explicit matrix of the kinetic quadratic form in the three symmetric momentum directions. -/
namespace Three.TriangleForm
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial Symmetry
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {P : Ideal Phase} {r : Snapshot} {q : Poly ℝ}


def M₁ (m : Data) := m.c11 * (Xcol ⋆₃ Xcol)
def M₂ (m : Data) := m.c22 * (Ycol ⋆₃ Ycol)
def M₃ (m : Data) := m.c11 * (Ycol ⋆₃ Ycol) + m.c22 * (Xcol ⋆₃ Xcol) - 2*m.c12*(Xcol ⋆₃ Ycol)
def U (m : Data) := -(m.c12 * (Xcol ⋆₃ Ycol))
def V₁ (m : Data) := m.c11 * (Xcol ⋆₃ Ycol) - m.c12 * (Xcol ⋆₃ Xcol)
def W (m : Data) := m.c22 * (Xcol ⋆₃ Ycol) - m.c12 * (Ycol ⋆₃ Ycol)

theorem a11 (m : Data) : entry m Xcol 0 Xcol 0 = M₁ m := by
  simp [entry,M₁,dot_zero,zero_dot]

theorem a22 (m : Data) : entry m 0 Ycol 0 Ycol = M₂ m := by
  simp [entry,M₂,dot_zero,zero_dot]

theorem a33 (m : Data) : entry m Ycol Xcol Ycol Xcol = M₃ m := by
  rw [entry,M₃,dot_comm Ycol Xcol]
  ring

theorem a12 (m : Data) : entry m Xcol 0 0 Ycol = U m := by
  simp [entry,U,dot_zero,zero_dot]

theorem a13 (m : Data) : entry m Xcol 0 Ycol Xcol = V₁ m := by
  simp [entry,V₁,zero_dot,sub_eq_add_neg]

theorem a14 (m : Data) : entry m Xcol 0 Ycol (Ycol+Xcol) = U m + V₁ m := by
  simp only [entry,U,V₁,dot_add,zero_dot]
  ring

theorem a44 (m : Data) : entry m Ycol (Ycol+Xcol) Ycol (Ycol+Xcol) =
    M₂ m + M₃ m + 2*W m := by
  simp only [entry,M₂,M₃,W,dot_add,add_dot,dot_comm Ycol Xcol]
  ring

end
end Three.TriangleForm
