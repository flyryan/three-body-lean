import LineBalanceCriterion

/-! Cancel the leading two terms of a putative relation using the Euler equation. -/
namespace Three.LineBalance
noncomputable section
open Polynomial
variable {a b c t q : ℝ}


def relation (U V W Z t : ℝ) : ℝ :=
  U*t^3*(1+t)^3+V*t*(1+t)*(1+2*t)+W*(1+t)^3+Z*t^3

theorem coefficients {U V W Z M L : ℝ} (r : Root a b c t) (m : U=(a+b)*M)
    (l : b*M=(a+b)*L) (p : relation U V W Z t=0) :
    (3*U-(3*a+b)*M-(3*a+2*b)*L)*t^4+
    (U+2*V+W+Z+(b+3*c)*M-(3*a+b)*L)*t^3+
    (3*V+3*W+(2*b+3*c)*M+(b+3*c)*L)*t^2+
    (V+3*W+(b+c)*M+(2*b+3*c)*L)*t+
    (W+(b+c)*L)=0 := by
  have e := r.polynomial
  unfold quintic at e
  unfold relation at p
  linear_combination p - (M*t+L)*e - (t^6+3*t^5)*m - t^5*l

theorem vanishing {U V W M L : ℝ} (ha : 0 < a) (hb : 0 < b)
    (m : U=(a+b)*M) (l : b*M=(a+b)*L)
    (i : 3*U-(3*a+b)*M-(3*a+2*b)*L=0)
    (j : V+3*W+(b+c)*M+(2*b+3*c)*L=0)
    (k : W+(b+c)*L=0) : V=0 := by
  have am : a*b*M=0 := by
    linear_combination -(a+b)*i + 3*(a+b)*m + (3*a+2*b)*l
  have m0 := (mul_eq_zero.mp am).resolve_left (mul_pos ha hb).ne'
  rw [m0,mul_zero] at l
  have l0 := (mul_eq_zero.mp l.symm).resolve_left (add_pos ha hb).ne'
  rw [l0,mul_zero,add_zero] at k
  rw [k,m0,l0] at j
  simpa using j

end
end Three.LineBalance
