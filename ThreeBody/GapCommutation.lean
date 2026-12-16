module

public import ThreeBody.PhysicalForces
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! # When do the relative force matrices at two configurations commute?

Use consecutive gaps U = Q₂ − Q₁, V = Q₃ − Q₂. After removing a scalar
matrix the coefficients depend linearly on just two inverse-cube differences.
Their determinant works even when one or both differences vanish.
-/
@[expose] public section
noncomputable section
namespace ThreeBody
variable {E : Type*} [NormedAddCommGroup E]

def gapContrast (Q : Bodies E) : ℝ × ℝ :=
  let c := (‖Q.2.2-Q.1‖^3)⁻¹
  ((‖leftGap Q‖^3)⁻¹-c, (‖rightGap Q‖^3)⁻¹-c)

namespace Masses
variable (M : Masses)

/-- Coefficients of the two gap accelerations in the order (U,V). -/
def gapMatrix (Q : Bodies E) : Matrix (Fin 2) (Fin 2) ℝ :=
  let a := (‖leftGap Q‖^3)⁻¹
  let b := (‖rightGap Q‖^3)⁻¹
  let c := (‖Q.2.2-Q.1‖^3)⁻¹
  M.G • !![-((M.m₁+M.m₂)*a + M.m₃*c), M.m₃*(b-c);
            M.m₁*(a-c), -((M.m₂+M.m₃)*b + M.m₁*c)]

theorem gap_accel [InnerProductSpace ℝ E] (Q : Bodies E) :
    leftGap (M.accel Q) =
      M.gapMatrix Q 0 0 • leftGap Q + M.gapMatrix Q 0 1 • rightGap Q ∧
    rightGap (M.accel Q) =
      M.gapMatrix Q 1 0 • leftGap Q + M.gapMatrix Q 1 1 • rightGap Q := by
  simp [gapMatrix, leftGap, rightGap, accel, pull]
  constructor <;> module

/-- For fixed masses and gravity, commutation is a test on the lengths alone.
This compares the second-order force matrices, not the first-order flow. -/
theorem gapMatrix_commute_iff (Q P : Bodies E) :
    Commute (M.gapMatrix Q) (M.gapMatrix P) ↔
      (gapContrast Q).1 * (gapContrast P).2 = (gapContrast Q).2 * (gapContrast P).1 := by
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    !![-(M.m₁*M.m₃), -((M.m₁+M.m₂)*M.m₃);
       M.m₁*(M.m₂+M.m₃), M.m₁*M.m₃]
  have hB : B ≠ 0 := by
    intro h
    exact (mul_pos M.h₁ M.h₃).ne' (by simpa [B] using congrArg (fun A => A 1 1) h)
  have bracket : M.gapMatrix Q * M.gapMatrix P - M.gapMatrix P * M.gapMatrix Q =
      (M.G^2 * ((gapContrast Q).1 * (gapContrast P).2 -
        (gapContrast Q).2 * (gapContrast P).1)) • B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gapMatrix, gapContrast, B] <;> ring
  rw [commute_iff_eq, ← sub_eq_zero, bracket, smul_eq_zero, or_iff_left hB,
    mul_eq_zero, or_iff_right (pow_pos M.grav 2).ne', sub_eq_zero]

end Masses
end ThreeBody
