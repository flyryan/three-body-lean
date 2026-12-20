import LineMinimalDerivative

/-! Remove the putative quotient before using minimality -/
namespace Three.LineMinimal
noncomputable section
open ZPlane LinePole Polynomial
variable {E L : Type*} [Field E] [Field L] {D Z : E → E} {F : L → L} {j : E →+* L} {p q : E[X]} {s : L} {H : E} {i n : ℕ}


def shift (d : Law D) (H : E) (p : E[X]) : E[X] :=
  byCoeff d p + C (ratio D H)*(C (p.natDegree:E)*p - X*derivative p)

def base (g : Law Z) (H : E) (p : E[X]) : E[X] :=
  byCoeff g p - C (ratio Z (p.coeff 0))*p + C (ratio Z H)*(X*derivative p)

def residual (d : Law D) (g : Law Z) (H : E) (p : E[X]) : E[X] :=
  X*shift d H p + base g H p

variable (d : Law D) (g : Law Z)

lemma root (v : Transport j D Z F s H) (e : eval₂ j s p = 0) :
    eval₂ j s (residual d g H p) = 0 := by
  have k := chain d g v p
  rw [e,v.law.zero,v.speed] at k
  simp only [residual,shift,base,eval₂_add,eval₂_sub,eval₂_mul,eval₂_C,eval₂_X,e]
  linear_combination -k

lemma slope (p : E[X]) (i : ℕ) :
    (X*derivative p).coeff i = (i:E)*p.coeff i := by
  cases i with
  | zero => rw [coeff_X_mul_zero,Nat.cast_zero,zero_mul]
  | succ i => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

lemma first (H : E) (p : E[X]) (i : ℕ) :
    (shift d H p).coeff i =
      D (p.coeff i) + ratio D H * (((p.natDegree:E) - i)*p.coeff i) := by
  rw [shift,coeff_add,coeff_C_mul,coeff_sub,coeff_C_mul,slope,byCoeff_at,sub_mul]

lemma second (H : E) (p : E[X]) (i : ℕ) :
    (base g H p).coeff i =
      Z (p.coeff i) - ratio Z (p.coeff 0)*p.coeff i +
      ratio Z H * ((i:E)*p.coeff i) := by
  rw [base,coeff_add,coeff_sub,byCoeff_at,coeff_C_mul,coeff_C_mul,slope]

end
end Three.LineMinimal
