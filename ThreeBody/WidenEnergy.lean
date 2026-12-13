module

public import ThreeBody.WidenGaps

/-! # A bound on the potential of the widened triangle -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Spread
open Sundman

/-- The sum of the three pair coefficients in the positive potential. -/
def sumCoeff (M : Masses) :=
  M.G*M.m₁*M.m₂ + M.G*M.m₂*M.m₃ + M.G*M.m₁*M.m₃

lemma sumCoeff_pos (M : Masses) : 0 < sumCoeff M := by
  have := M.grav
  have := M.h₁
  have := M.h₂
  have := M.h₃
  unfold sumCoeff
  positivity

lemma sumCoeff_eq (M : Masses) : sumCoeff M = M.G*M.total*weight M := by
  have := M.total_pos
  unfold sumCoeff weight
  field_simp

lemma harmonic_term {x y : ℝ} (hx : 0 < x) (ht : 0 ≤ t)
    (hy : x+t ≤ y) (hk : 0 < k) (g z : ℝ) :
    k/y * (z+g*t)^2 ≤ k/x*z^2 + k*g^2*t := by
  have hp := add_pos_of_pos_of_nonneg hx ht
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hk.le hp hy)
    (sq_nonneg (z+g*t))).trans
  field_simp
  linarith only [mul_nonneg ht (sq_nonneg (z-x*g))]

lemma enlarged (ho : ordinary Q) (ht : 0 ≤ t) : ordinary (Q+t • wide Q) := by
  obtain ⟨ha,hb,hc⟩ := wide_gaps ho ht
  obtain ⟨hx,hy,hz⟩ := lengths ho
  refine ⟨(add_pos_of_pos_of_nonneg hx ht).trans_le ha,
    (add_pos_of_pos_of_nonneg hy ht).trans_le hb,?_⟩
  rw [gap_sum]
  exact (add_pos_of_pos_of_nonneg hz ht).trans_le hc

theorem widened (M : Masses) (ho : ordinary Q) (ht : 0 ≤ t)
    (hg : sumCoeff M*g = h) (hz : M.binding Q*b = h) :
    M.binding (Q+t • wide Q) * (b+g*t)^2 ≤ h * (b+g*t) := by
  obtain ⟨ha,hb,hc⟩ := wide_gaps ho ht
  obtain ⟨hx,hy,hz'⟩ := lengths ho
  have h₁ := harmonic_term hx ht ha (mul_pos (mul_pos M.grav M.h₁) M.h₂) g b
  have h₂ := harmonic_term hy ht hb (mul_pos (mul_pos M.grav M.h₂) M.h₃) g b
  have h₃ := harmonic_term hz' ht hc (mul_pos (mul_pos M.grav M.h₁) M.h₃) g b
  unfold leftGap at h₁
  unfold rightGap at h₂
  unfold Masses.binding at hz ⊢
  unfold sumCoeff at hg
  linarith only [h₁,h₂,h₃,congrArg (· * b) hz,congrArg (· * (g*t)) hg]

end Spread

end ThreeBody.Release
