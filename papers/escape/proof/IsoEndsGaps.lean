import IsoEndsLeading

/-! Rational-order intervals for the four leading values. -/
namespace Three.IsoEnds
noncomputable section
open LogPole LinePole LineValue LineTame IsoIndicial IsoTaylor IsoRead
variable {K E : Type*} [Field K] [Field E] {P : LineValue.Point K E}
  {H : E → E} {z L : E} {e l X Y : K}


variable [CharZero K]

lemma infinity_two (r : ℚ) (_ : 0<r) (h : r<1) :
    (qᵢ : Row K).indicial 2 r ≠ 0 := by
  have g : (qᵢ : Row K).indicial 2 r = ((r:K)-1)*(2*r-3) := by
    unfold Row.indicial
    simp only [qᵢ]
    ring
  rw [g]
  have x : (r-1)*(2*r-3) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  exact_mod_cast x

lemma infinity_half (r : ℚ) (w : 0<r) (h : r<2) :
    (qᵢ : Row K).indicial (1/2) r ≠ 0 := by
  have g : (qᵢ : Row K).indicial (1/2) r = ((r:K)-3)*(r+2)/2 := by
    simp only [Row.indicial,qᵢ]
    ring
  rw [g]
  have x : (r-3)*(r+2)/2 ≠ 0 := div_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by decide)
  exact_mod_cast x

lemma zero_high (r : ℚ) (h : r<2) (w : r≠1) :
    (q₀ : Row K).indicial 16 r ≠ 0 := by
  have g : (q₀ : Row K).indicial 16 r = -8*((r:K)-1)*(2*r-5) := by
    simp only [Row.indicial,q₀]
    ring
  rw [g]
  have x : -8*(r-1)*(2*r-5) ≠ 0 := mul_ne_zero
    (mul_ne_zero (by decide) (sub_ne_zero.mpr w)) (by linarith)
  exact_mod_cast x

lemma zero_low (r : ℚ) (w : 0<r) (h : r<2) :
    (q₀ : Row K).indicial (8/3) r ≠ 0 := by
  have g : (q₀ : Row K).indicial (8/3) r = -8*((r:K)^2-r-15)/3 := by
    simp only [Row.indicial,q₀]
    ring
  rw [g]
  have x : -8*(r^2-r-15)/3 ≠ 0 := by nlinarith [mul_pos w (sub_pos.mpr h)]
  exact_mod_cast x

end
end Three.IsoEnds
