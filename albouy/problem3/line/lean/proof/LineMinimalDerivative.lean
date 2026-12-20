import LineMinimalChoice

/-! Differentiation at a root when the coefficients depend on two coordinates -/
namespace Three.LineMinimal
noncomputable section
open ZPlane LinePole Polynomial
variable {E L : Type*} [Field E] [Field L] {D Z : E → E} {F : L → L} {j : E →+* L} {p q : E[X]} {s : L} {H : E} {i n : ℕ}


structure Transport (j : E →+* L) (D Z : E → E) (F : L → L) (s : L) (H : E) : Prop where
  law : Law F
  coeff : ∀ x, F (j x) = j (Z x)+s*j (D x)
  speed : F s = s*(j (ratio Z H)-s*j (ratio D H))

variable (d : Law D) (g : Law Z) (v : Transport j D Z F s H)
include v

lemma chain (p : E[X]) :
    F (eval₂ j s p) =
      eval₂ j s (byCoeff g p) + s*eval₂ j s (byCoeff d p) +
      eval₂ j s (derivative p)*F s := by
  induction p using Polynomial.induction_on with
  | C x =>
    rw [eval₂_C,v.coeff,byCoeff_C,byCoeff_C,eval₂_C,eval₂_C,derivative_C,eval₂_zero]
    ring
  | add p q h k =>
    rw [eval₂_add,v.law.add,h,k,(byCoeff_law d).add,(byCoeff_law g).add,map_add]
    simp only [eval₂_add]
    ring
  | monomial n a h =>
    rw [pow_succ,←mul_assoc,derivative_mul,derivative_X,mul_one,
        prodD (byCoeff_law d),prodD (byCoeff_law g),byCoeff_X,byCoeff_X,
        eval₂_mul,prodD v.law,h]
    simp only [eval₂_mul,eval₂_add,eval₂_X,eval₂_zero]
    ring

end
end Three.LineMinimal
