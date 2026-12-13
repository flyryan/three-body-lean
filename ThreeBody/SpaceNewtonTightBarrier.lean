module

public import ThreeBody.SpaceNewtonTube

/-! # A quartic majorant for the second-order position error. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Tight
variable {i₀ i₁ j₀ j₁ q₀ q₁ q₂ q₃ q₄ C D₀ : ℝ}

/-- Coefficients in the divided-power basis, i.e. the first five
derivatives at the initial point. -/
def height (a b c d e x : ℝ) :=
  a + b*x + c*x^2/2 + d*x^3/6 + e*x^4/24

def pace (b c d e x : ℝ) := b+c*x+d*x^2/2+e*x^3/6
def bend (c d e x : ℝ) := c+d*x+e*x^2/2

lemma height_diff (a b c d e x : ℝ) :
    HasDerivAt (height a b c d e) (pace b c d e x) x := by
  have hx := hasDerivAt_id' x
  have h₁ := (hx.const_mul b).const_add a
  have h₂ := ((hx.pow 2).const_mul c).div_const 2
  have h₃ := ((hx.pow 3).const_mul d).div_const 6
  have h₄ := ((hx.pow 4).const_mul e).div_const 24
  convert ((h₁.add h₂).add h₃).add h₄ using 1
  · rfl
  simp [pace]
  ring

lemma pace_diff (b c d e x : ℝ) :
    HasDerivAt (pace b c d e) (bend c d e x) x := by
  have hx := hasDerivAt_id' x
  have h₁ := (hx.const_mul c).const_add b
  have h₂ := ((hx.pow 2).const_mul d).div_const 2
  have h₃ := ((hx.pow 3).const_mul e).div_const 6
  convert (h₁.add h₂).add h₃ using 1
  · rfl
  simp [bend]
  ring

structure Barrier (a b c d e L J : ℝ) : Prop where
  b0 : 0 ≤ b
  c0 : 0 ≤ c
  d0 : 0 ≤ d
  e0 : 0 ≤ e
  lip : 0 ≤ L
  c2 : J + L*a ≤ c
  c3 : L*b ≤ d
  c4 : L*(c+d/3+e/12) ≤ e

variable (B₀ : Barrier q₀ q₁ q₂ q₃ q₄ C D₀)

include B₀
lemma Barrier.height_le (hx : x ∈ Icc (0:ℝ) 1) :
    height q₀ q₁ q₂ q₃ q₄ x ≤ height q₀ q₁ q₂ q₃ q₄ 1 := by
  unfold height
  gcongr
  all_goals first | exact B₀.b0 | exact B₀.c0 | exact B₀.d0 | exact B₀.e0 | exact hx.1 | exact hx.2

lemma Barrier.pace_le (hx : x ∈ Icc (0:ℝ) 1) :
    pace q₁ q₂ q₃ q₄ x ≤ pace q₁ q₂ q₃ q₄ 1 := by
  unfold pace
  gcongr
  all_goals first | exact B₀.c0 | exact B₀.d0 | exact B₀.e0 | exact hx.1 | exact hx.2

theorem Barrier.dominates (hx : x ∈ Icc (0:ℝ) 1) :
    D₀ + C*height q₀ q₁ q₂ q₃ q₄ x ≤ bend q₂ q₃ q₄ x := by
  have hs : q₂+q₃*x/3+q₄*x^2/12 ≤ q₂+q₃/3+q₄/12 := by
    have hd := mul_le_of_le_one_right B₀.d0 hx.2
    have he := mul_le_of_le_one_right B₀.e0 (pow_le_one₀ hx.1 hx.2 : x^2 ≤ 1)
    linarith only [hd,he]
  have h := (mul_le_mul_of_nonneg_left hs B₀.lip).trans B₀.c4
  unfold height bend
  linarith only [B₀.c2, mul_le_mul_of_nonneg_right B₀.c3 hx.1,
    mul_le_mul_of_nonneg_right h (sq_nonneg x)]

end Tight

end Newton

end ThreeBody.Space
