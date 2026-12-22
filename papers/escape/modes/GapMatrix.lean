import Gravity
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! The two gap accelerations and the determinant of their commutator.
The coefficients act on the column of consecutive edges B−A, C−B. -/
namespace Three.GapModes
noncomputable section
open RealPhase

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def weight (q : Triple) (i : Edge) : ℝ := (RealPhase.dist q.pair i ^ 3)⁻¹

def block (m : Data) (q : Triple) : Mat :=
  let a := weight q .x
  let b := weight q .y
  let c := weight q .z
  m.G • !![-((m.m₁ + m.m₂)*a + m.m₃*c), m.m₃*(b-c);
           m.m₁*(a-c), -((m.m₂ + m.m₃)*b + m.m₁*c)]

theorem acceleration (m : Data) (q : Triple) :
    (m.acceleration q).b - (m.acceleration q).a =
      block m q 0 0 • (q.b-q.a) + block m q 0 1 • (q.c-q.b) ∧
    (m.acceleration q).c - (m.acceleration q).b =
      block m q 1 0 • (q.b-q.a) + block m q 1 1 • (q.c-q.b) := by
  constructor <;> funext i <;>
    simp [block, weight, Triple.dist_x, Triple.dist_y, Triple.dist_z,
      Data.acceleration, Data.pull, div_eq_mul_inv] <;> ring

def bracket (m : Data) (p q : Triple) : Mat :=
  block m p * block m q - block m q * block m p

def wedge (p q : Triple) : ℝ :=
  (weight p .x - weight p .z) * (weight q .y - weight q .z) -
  (weight p .y - weight p .z) * (weight q .x - weight q .z)

private def massBlock (m : Data) : Mat :=
  !![-(m.m₁*m.m₃), -((m.m₁+m.m₂)*m.m₃);
     m.m₁*(m.m₂+m.m₃), m.m₁*m.m₃]

private lemma factor (m : Data) (p q : Triple) :
    bracket m p q = (m.G^2 * wedge p q) • massBlock m := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block, bracket, wedge, massBlock] <;> ring

theorem determinant (m : Data) (p q : Triple) :
    (bracket m p q).det =
      (m.G^2 * wedge p q)^2 * (m.m₁*m.m₂*m.m₃*(m.m₁+m.m₂+m.m₃)) := by
  rw [factor, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two]
  congr 1
  simp [massBlock]
  ring

theorem positive_iff (m : Data) (p q : Triple) :
    0 < (bracket m p q).det ↔ wedge p q ≠ 0 := by
  rw [determinant]
  have hp := m.h₁
  have hq := m.h₂
  have hr := m.h₃
  have hg := m.hG
  constructor
  · rintro h z
    simp [z] at h
  intro w
  positivity

theorem commute_iff (m : Data) (p q : Triple) :
    Commute (block m p) (block m q) ↔ wedge p q = 0 := by
  rw [commute_iff_eq, ← sub_eq_zero]
  change bracket m p q = 0 ↔ _
  constructor
  · intro h
    by_contra ne
    have d := (positive_iff m p q).mpr ne
    simp [h] at d
  intro h
  rw [factor, h, mul_zero, zero_smul]

open Matrix

/-- Only the line is fixed; its eigenvalue may vary with time. -/
def commonLine (m : Data) (J : Set ℝ) (p : ℝ → Triple) :=
  ∃ x : Fin 2 → ℝ, x ≠ 0 ∧ ∀ t ∈ J, ∃ a : ℝ, block m (p t) *ᵥ x = a • x

lemma commonLine.commute {m : Data} {J : Set ℝ} {p : ℝ → Triple}
    (h : commonLine m J p) {s t : ℝ} (i : s ∈ J) (j : t ∈ J) :
    Commute (block m (p s)) (block m (p t)) := by
  obtain ⟨x,n,g⟩ := h
  obtain ⟨a,ha⟩ := g s i
  obtain ⟨b,hb⟩ := g t j
  have zero : (bracket m (p s) (p t)).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨x,n,?_⟩
    rw [bracket, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ha, hb,
      mulVec_smul, mulVec_smul, ha, hb, smul_smul, smul_smul, mul_comm b, sub_self]
  apply (commute_iff _ _ _).mpr
  by_contra ne
  exact ((positive_iff _ _ _).mpr ne).ne' zero

end
end Three.GapModes
