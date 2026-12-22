import ExitQuarticQuadratics

/-! The one available quadratic remainder in the double-sign character. -/
namespace Three.ExitQuartic
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial ExitPole ExitLimitPoly
variable {K : Type} [Field K] [CharZero K] {a b h u v w : K}
  {E : Type} [Field E] {D : E → E} {s x : E} {i : K →+* E} {j : FieldOf K →+* E}


def allowed (a b h u v w : K) :=
  ∃ k : K, u= -(h*a^2)*k ∧ v=(h^2+b^2-a^2)*k ∧ w=h*k

omit [CharZero K] in
theorem column (a b h : K) :
    2*(Q a 0*Q b h)*derivative (Q a 0)-derivative (Q a 0*Q b h)*Q a 0=
    2*Q a 0*three (-(h*a^2)) (h^2+b^2-a^2) h := by
  rw [derivative_mul,Q_deriv,Q_deriv]
  simp only [three,Q,map_pow,map_mul,map_neg,map_add,map_sub,map_zero]
  ring

theorem read {k : K} (c : three u v w=three (-(h*a^2)) (h^2+b^2-a^2) h * C k) :
    allowed a b h u v w := by
  have e (x : K) : u+v*x+w*x^2= (-(h*a^2)+(h^2+b^2-a^2)*x+h*x^2)*k := by
    simpa only [three,eval_add,eval_mul,eval_pow,eval_C,eval_X] using congrArg (Polynomial.eval x) c
  refine ⟨k,?_,?_,?_⟩
  · simpa using e 0
  · apply mul_left_cancel₀ (by norm_num : (2:K)≠0)
    linear_combination e 1 - e (-1)
  apply mul_left_cancel₀ (by norm_num : (2:K)≠0)
  linear_combination e 1 + e (-1) - 2*e 0

theorem remainder [IsAlgClosed K] (d : sep a b h) {B : K[X]}
    (e : 2*(Q a 0*Q b h)*derivative B-derivative (Q a 0*Q b h)*B=2*(Q a 0*three u v w)) :
    allowed a b h u v w := by
  have deg : (Q a 0*Q b h).natDegree=4 := by
    rw [natDegree_mul (Q_ne _ _) (Q_ne _ _),Q_degree,Q_degree]
  obtain ⟨k,f⟩:=ExitLimitPoly.factor (product_simple d) (Q_ne _ _) (dvd_mul_right _ _)
    (column _ _ _) (by rw [deg];exact Nat.add_le_add (small _ _ _) le_rfl)
    (by rw [deg];exact Nat.add_le_add (small _ _ _) le_rfl) e
  exact read f

end
end Three.ExitQuartic
