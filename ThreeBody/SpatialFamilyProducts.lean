module

public import ThreeBody.SpatialFamilyCube

/-! # The three gravitational products when all four physical parameters vary -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Family
open Enclosures.TestFlight (problem)
variable {M : Masses} {Q V X Y : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {a r : ℝ} {ε δ : ℚ}

/-- Multiplication of two independently perturbed parameters introduces
a second-order term. Keep it in the estimate. -/
theorem product_error {x y z : ℝ} (hx : |x-1| ≤ r) (hy : |y-z| ≤ r)
    (hz : 0 ≤ z) : |x*y - z| ≤ (1 + z + r)*r := by
  have hr := (abs_nonneg _).trans hy
  have h₁ : |y| ≤ z+r := by
    have h := abs_add_le z (y-z)
    rw [add_sub_cancel,abs_of_nonneg hz] at h
    exact h.trans (add_le_add_right hy _)
  calc
    |x*y-z| = |(x-1)*y + (y-z)| := by congr 1; ring
    _ ≤ |x-1| * |y| + |y-z| := by rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ r*(z+r)+r := add_le_add (mul_le_mul hx h₁ (abs_nonneg _) hr) hy
    _ = (1+z+r)*r := by ring

theorem Parameters.products (h : Parameters r M) (hr : r ≤ 1/65536) :
    |M.G*M.m₁-3| ≤ 7*r ∧ |M.G*M.m₂-4| ≤ 7*r ∧ |M.G*M.m₃-5| ≤ 7*r := by
  have hn := (abs_nonneg _).trans h.gravity
  refine ⟨(product_error h.gravity h.a (by norm_num)).trans ?_,
    (product_error h.gravity h.b (by norm_num)).trans ?_,
    (product_error h.gravity h.c (by norm_num)).trans ?_⟩ <;>
    exact mul_le_mul_of_nonneg_right (by linarith) hn

theorem Parameters.total (h : Parameters r M) (hr : r ≤ 1/65536) :
    M.G*M.total ≤ 12+21*r := by
  obtain ⟨ha,hb,hc⟩ := h.products hr
  rw [Masses.total,mul_add,mul_add]
  linarith only [(abs_le.mp ha).2,(abs_le.mp hb).2,(abs_le.mp hc).2]

end Newton.Family

end ThreeBody.Space
