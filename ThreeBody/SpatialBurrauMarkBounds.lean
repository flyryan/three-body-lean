module

public import ThreeBody.SpatialBurrauArrival

/-! # Controlling angular error without dividing by the eccentricity -/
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

/-- Perturbation of the angular speed in the rotating anomaly frame. -/
def error (a b c d η ζ χ : ℝ) :=
  (along a b c d * η + across a b c d * ζ - (a^2+b^2)*χ) / (d*(a^2+b^2))

lemma Mark.nonzero (h : Mark a b c d) : d ≠ 0 :=
  abs_pos.mp (by linarith only [h.safe])

lemma Mark.error_le (h : Mark a b c d) {η ζ χ : ℝ} :
    |error a b c d η ζ χ| ≤ 16*(|η|+|ζ|+|χ|) := by
  have hr := h.radius
  have hd := abs_pos.mpr h.nonzero
  have hA : |along a b c d| ≤ a^2+b^2 := by
    apply le_of_sq_le_sq _ hr.le
    rw [sq_abs,←h.identity]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hB : |across a b c d| ≤ a^2+b^2 := by
    apply le_of_sq_le_sq _ hr.le
    rw [sq_abs,←h.identity]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [error,abs_div,abs_mul d,abs_of_pos hr,div_le_iff₀ (mul_pos hd hr)]
  apply (abs_sub _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos hr]
  have he := mul_le_mul_of_nonneg_right h.safe
    (show 0 ≤ (a^2+b^2)*(|η|+|ζ|+|χ|) by positivity)
  linarith only [mul_le_mul_of_nonneg_right hA (abs_nonneg η),
    mul_le_mul_of_nonneg_right hB (abs_nonneg ζ),he]

lemma root_rate {F G H : ℝ → ℝ} {ω η ζ χ : ℝ}
    (hj : j = 1 ∨ j = -1) (hh : (1/16:ℝ)^2 ≤ discr (F t) (G t) (H t))
    (hf : HasDerivAt F (ω*G t+η) t) (hg : HasDerivAt G (-ω*F t+ζ) t)
    (hh' : HasDerivAt H χ t) :
    HasDerivAt (fun s => root j (F s) (G s) (H s))
      ((F t*η+G t*ζ-H t*χ)/root j (F t) (G t) (H t)) t := by
  have hz : 0 < discr (F t) (G t) (H t) := lt_of_lt_of_le (by norm_num) hh
  have hm : HasDerivAt (fun s => discr (F s) (G s) (H s))
      (2*(F t*η+G t*ζ-H t*χ)) t := by
    convert! ((hf.pow 2).add (hg.pow 2)).sub (hh'.pow 2) using 1
    ring
  convert! (hm.sqrt hz.ne').const_mul j using 1
  have hp := Real.sqrt_pos.mpr hz
  unfold root
  rcases hj with rfl|rfl <;> field_simp

end Anomaly

end Burrau

end ThreeBody.Space
