module

public import ThreeBody.SpaceNewtonDecodeForecast

/-! # Finite accuracy budget for any common multiplier in the certified interval -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon.Recover
open Local
variable {p q : Coeff} {i₀ j₀ : Index} {η : ℝ}
variable {τ d₀ : Fin 7 → ℝ} {f f₀ : Index → ℚ}
variable {a₀ b₀ y₀ w₀ : ℚ} {m₀ : ℕ}

set_option maxHeartbeats 1200000 in
theorem ceilings : ∀ i : Index,
    ((pickOutput i).radius:ℤ) * 2^80 + tailCost (coefficients i) * 2^12 ≤ Seven.base := by
  decide +kernel

theorem tail_nonneg (l : Coeff) : 0 ≤ (tailCost l:ℚ) := by
  induction l with
  | nil => simp [tailCost]
  | cons a l ih => rw [tailCost,Int.cast_add,Int.cast_natCast]; positivity

/-- If the multiplier is known within 2^(-b), the forward estimates are
good to 2^(-b-13) in each physical output, for b up through 67. -/
theorem budget_bits (m : ℚ) {δ : ℚ} {b : ℕ}
    (hb : b ≤ 67) (hδ : δ ≤ 1 / 2^b) (i : Index) :
    (predict m δ i).radius ≤ 1 / 2^(b+13) := by
  have hx : (0:ℚ) < Seven.base := by norm_num [Seven.base]
  have hc : ((pickOutput i).radius:ℚ) * 2^80 +
      (tailCost (coefficients i):ℚ)*2^12 ≤ Seven.base := by exact_mod_cast ceilings i
  have hu : ((pickOutput i).radius:ℚ) * 2^(b+13) ≤ ((pickOutput i).radius:ℚ) * 2^80 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  have hs : δ*(2:ℚ)^b ≤ 1 := (le_div_iff₀ (by positivity)).mp hδ
  have hl := mul_le_mul_of_nonneg_left hs (tail_nonneg (coefficients i))
  change (((pickOutput i).radius:ℚ) + tailCost (coefficients i)*(δ/2)) / Seven.base ≤ _
  rw [div_le_div_iff₀ hx (by positivity),one_mul,add_mul]
  refine (add_le_add hu ?_).trans hc
  rw [pow_add]
  linarith only [hl]

/-- Exact integer witness that the same table alone does not offer
a uniform 82-bit interval via this evaluator, even at zero input error. -/
theorem table_floor : 1/(2:ℚ)^82 < (predict 0 0 13).radius := by decide +kernel

theorem from_bits {m : ℚ} {b : ℕ} (hx : |x| ≤ 1) (he : Seven.Within x τ d₀)
    (hm : |(m:ℝ)| ≤ 2) (hb : b ≤ 67) (hp : |2*x-(m:ℝ)| ≤ 1/2^b) (i : Index) :
    |reading τ d₀ i - ((predict m (1/2^b) i).center:ℝ)| ≤ 1/2^(b+13) := by
  have h := forward (δ:=1/2^b) hx he hm (by push_cast; exact hp) i
  exact h.trans (by simpa using (Rat.cast_le (K:=ℝ)).mpr (budget_bits m hb le_rfl i))

end Ribbon.Recover

end Newton

end ThreeBody.Space
