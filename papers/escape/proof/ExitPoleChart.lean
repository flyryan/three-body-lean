import ExitPoleDenominator

/-! Clearing the differential equation in the rational subfield. -/
namespace Three.ExitPole
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial 
variable {K : Type} [Field K] [CharZero K] {p q N P B : K[X]} {a : K} {j : ℕ}
  {E : Type} [Field E] {D : E → E} {x : E} {φ : K[X] →+* E} {ι : FieldOf K →+* E}


omit [CharZero K] in
lemma step (l : Law D) (d : D (φ X)=1) (c : ∀ a,D (φ (C a))=0) (p : K[X]) :
    D (φ p)=φ (derivative p) := by
  induction p using Polynomial.induction_on with
  | C a => rw [c,derivative_C,map_zero]
  | add p q f g => rw [map_add,l.add,f,g,map_add,map_add]
  | monomial n a f =>
    rw [pow_succ,←mul_assoc,derivative_mul,derivative_X,map_mul,prodD l,f,d]
    simp only [map_add,map_mul,map_one]

def law (φ : K[X] →+* E) (D : E → E) (j : ℕ) (N P : K[X]) (x : E) :=
  2*φ N*D x - (j:E)*φ (derivative N)*x = 2*φ P

omit [CharZero K] in
lemma clear (l : Law D) (d : D (φ X)=1) (c : ∀ a,D (φ (C a))=0)
    (f : Function.Injective φ) (e : law φ D j N P x)
    (h : φ q*x=φ p) : equation j N P p q := by
  have t := congrArg D h
  rw [prodD l,step l d c,step l d c] at t
  unfold equation
  apply f
  simp only [map_sub,map_mul,map_natCast,map_ofNat,map_pow,← h,← t]
  unfold law at e
  linear_combination φ q ^ 2 * e

end
end Three.ExitPole
