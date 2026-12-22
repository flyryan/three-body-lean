module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # A drop in physical coordinates

Distances, forces and conserved quantities are expressed in the three
particle positions and velocities. The strict Gram inequality defines a
triangle in any real inner product space.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Variational
def independent (x y : E) := 0 < ‖x‖^2*‖y‖^2-⟪x,y⟫^2

end Variational
open Variational (independent)

abbrev Bodies (E : Type*) := E × E × E

def leftGap (Q : Bodies E) := Q.2.1 - Q.1
def rightGap (Q : Bodies E) := Q.2.2 - Q.2.1
def triangle (Q : Bodies E) := independent (leftGap Q) (rightGap Q)

omit [InnerProductSpace ℝ E] in
lemma gap_sum (Q : Bodies E) : leftGap Q + rightGap Q = Q.2.2 - Q.1 := by
  unfold leftGap rightGap
  abel

/-- A displacement divided by the cube of its length. This expression
is used for the physical equations only at nonzero displacements. -/
def pull (u : E) := (‖u‖^3)⁻¹ • u

structure Masses where
  m₁ : ℝ
  m₂ : ℝ
  m₃ : ℝ
  G : ℝ
  h₁ : 0 < m₁
  h₂ : 0 < m₂
  h₃ : 0 < m₃
  grav : 0 < G

namespace Masses
variable (M : Masses)
def total := M.m₁ + M.m₂ + M.m₃
lemma total_pos : 0 < M.total := add_pos (add_pos M.h₁ M.h₂) M.h₃

def center (Q : Bodies E) :=
  M.total⁻¹ • (M.m₁ • Q.1 + M.m₂ • Q.2.1 + M.m₃ • Q.2.2)

/-- Newtonian acceleration of each labeled body. In the applications below
the three pair distances are positive everywhere on the open time interval. -/
def accel (Q : Bodies E) : Bodies E :=
  (M.G • (M.m₂ • pull (Q.2.1-Q.1) + M.m₃ • pull (Q.2.2-Q.1)),
   M.G • (M.m₃ • pull (Q.2.2-Q.2.1) - M.m₁ • pull (Q.2.1-Q.1)),
   M.G • (-(M.m₁ • pull (Q.2.2-Q.1)) - M.m₂ • pull (Q.2.2-Q.2.1)))

theorem center_accel (Q : Bodies E) : M.center (M.accel Q) = 0 := by
  unfold center accel
  module

/-- Centered mass inner product expressed in pair differences. -/
def relative (Q V : Bodies E) :=
  M.m₁*M.m₂/M.total * ⟪Q.2.1-Q.1,V.2.1-V.1⟫ +
  M.m₂*M.m₃/M.total * ⟪Q.2.2-Q.2.1,V.2.2-V.2.1⟫ +
  M.m₁*M.m₃/M.total * ⟪Q.2.2-Q.1,V.2.2-V.1⟫

def spread (Q : Bodies E) := M.relative Q Q

def binding (Q : Bodies E) :=
  M.G*M.m₁*M.m₂/‖Q.2.1-Q.1‖ + M.G*M.m₂*M.m₃/‖Q.2.2-Q.2.1‖ +
    M.G*M.m₁*M.m₃/‖Q.2.2-Q.1‖

def energyOf (Q V : Bodies E) := M.spread V/2 - M.binding Q

end Masses

def components (Q : Bodies E) (u : E) : Bodies ℝ :=
  (⟪Q.1,u⟫,⟪Q.2.1,u⟫,⟪Q.2.2,u⟫)

def Masses.angular (M : Masses) (Q V : Bodies E) (u z : E) :=
  M.relative (components Q u) (components V z) -
  M.relative (components V u) (components Q z)

namespace Uniform
def d12 (Q : Bodies E) := ‖Q.2.1-Q.1‖^2
def d23 (Q : Bodies E) := ‖Q.2.2-Q.2.1‖^2
def d13 (Q : Bodies E) := ‖Q.2.2-Q.1‖^2
end Uniform

namespace Gaps
def regular (u w : E) : Prop := 0 < ‖u‖ ∧ 0 < ‖w‖ ∧ 0 < ‖u+w‖
end Gaps

namespace Sundman
variable {Q : Bodies E}

def ordinary (Q : Bodies E) := Gaps.regular (leftGap Q) (rightGap Q)

-- Keep the published argument name M. The assertion is purely geometric.
set_option linter.unusedVariables false in
lemma ordinary_triangle (M : Masses) (h : triangle Q) : ordinary Q := by
  unfold triangle Variational.independent at h
  refine ⟨norm_pos_iff.mpr ?_,norm_pos_iff.mpr ?_,norm_pos_iff.mpr ?_⟩
  · intro hz
    simp [hz] at h
  · intro hz
    simp [hz] at h
  · intro hz
    rw [eq_neg_of_add_eq_zero_left hz, norm_neg, inner_neg_left,
      real_inner_self_eq_norm_sq, neg_sq, ← sq, sub_self] at h
    exact (lt_irrefl _ h)

omit [InnerProductSpace ℝ E] in
lemma lengths (h : ordinary Q) :
    0 < ‖Q.2.1-Q.1‖ ∧ 0 < ‖Q.2.2-Q.2.1‖ ∧ 0 < ‖Q.2.2-Q.1‖ := by
  have ht := h.2.2
  rw [gap_sum] at ht
  exact ⟨h.1,h.2.1,ht⟩

omit [InnerProductSpace ℝ E] in
lemma binding_pos (M : Masses) (h : ordinary Q) : 0 < M.binding Q := by
  obtain ⟨ha,hb,hc⟩ := lengths h
  have := M.h₁
  have := M.h₂
  have := M.h₃
  have := M.grav
  unfold Masses.binding
  positivity

end Sundman

namespace Release
/-- The endpoints lie in an ordinary Newtonian motion. All three
velocities are zero at time zero. -/
structure Drop (M : Masses) (T : ℝ) (q v : ℝ → Bodies E) : Prop where
  time : 0 < T
  rest : v 0 = 0
  rank : ∀ t ∈ Icc 0 T, triangle (q t)
  speed : ∀ t ∈ Icc 0 T, HasDerivAt q (v t) t
  newton : ∀ t ∈ Icc 0 T, HasDerivAt v (M.accel (q t)) t

end Release
end ThreeBody
