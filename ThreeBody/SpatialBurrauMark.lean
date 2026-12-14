module

public import ThreeBody.SpatialBurrauDiscriminant

/-! # Recognizing a prescribed anomaly with an oriented angle -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Burrau
open Seven (masses initial)
variable {P Z : Triple3} {B C U W : E} {j : ℝ}

variable {A L : E}

namespace Anomaly
variable {u v : ℝ → E} {N : E}

def root (j a b c : ℝ) := j * √(discr a b c)
def along (a b c d : ℝ) := a*c+b*d
def across (a b c d : ℝ) := b*c-a*d

/-- The current and desired coordinates on the anomaly circle. -/
structure Mark (a b c d : ℝ) : Prop where
  same : a^2+b^2 = c^2+d^2
  safe : 1/16 ≤ |d|

lemma mark (hj : j = 1 ∨ j = -1) (hh : (1/16:ℝ)^2 ≤ discr a b c) :
    Mark a b c (root j a b c) := by
  have hd : root j a b c ^2 = discr a b c := by
    rw [root,mul_pow,Real.sq_sqrt (le_trans (sq_nonneg _) hh)]
    rcases hj with rfl|rfl <;> ring
  refine ⟨by unfold discr at hd; linarith only [hd],le_of_sq_le_sq ?_ (abs_nonneg _)⟩
  rw [sq_abs,hd]
  exact hh

lemma Mark.radius (h : Mark a b c d) : 0 < a^2+b^2 := by
  rw [h.same]
  have hd : 0 < |d| := by linarith only [h.safe]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (abs_pos.mp hd))

lemma Mark.identity (h : Mark a b c d) :
    along a b c d ^2 + across a b c d ^2 = (a^2+b^2)^2 := by
  unfold along across
  linear_combination -(a^2+b^2)*h.same

lemma Mark.positive (h : Mark a b c d) :
    0 < along a b c d ^2 + across a b c d ^2 := by
  rw [h.identity]
  exact sq_pos_of_pos h.radius

lemma Mark.reached (h : Mark a b c d) (hc : across a b c d = 0 ∧ 0 < along a b c d) :
    a = c ∧ b = d := by
  have hh := h.identity
  rw [hc.1,zero_pow (by decide : 2 ≠ 0),add_zero] at hh
  have he := (sq_eq_sq₀ hc.2.le h.radius.le).mp hh
  unfold along at he
  have hz : (a-c)^2+(b-d)^2 = 0 := by linarith only [he,h.same]
  constructor <;> nlinarith only [hz,sq_nonneg (a-c),sq_nonneg (b-d)]

end Anomaly

end Burrau

end ThreeBody.Space
