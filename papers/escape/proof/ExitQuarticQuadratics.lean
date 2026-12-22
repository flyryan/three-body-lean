import ExitLimitPolyFinal

/-! The discriminant factors for two signed impact parameters. -/
namespace Three.ExitQuartic
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial ExitPole ExitLimitPoly
variable {K : Type} [Field K] [CharZero K] {a b h u v w : K}
  {E : Type} [Field E] {D : E → E} {s x : E} {i : K →+* E} {j : FieldOf K →+* E}


def sep (a b h : K) := a ≠ 0 ∧ b ≠ 0 ∧ ((a-b)^2+h^2)*((a+b)^2+h^2)≠0

def Q (a h : K) : K[X] := (X+C h)^2+C (a^2)

def three (u v w : K) : K[X] := C u+C v*X+C w*X^2

omit [CharZero K] in
theorem Q_degree (a h : K) : (Q a h).natDegree=2 := by
  have t : (C (a^2)).natDegree<((X+C h)^2).natDegree:=by
    rw [natDegree_C,natDegree_pow,natDegree_X_add_C];decide
  rw [Q,natDegree_add_eq_left_of_natDegree_lt t,natDegree_pow,natDegree_X_add_C]

omit [CharZero K] in
lemma Q_ne (a h : K) : Q a h ≠ 0 := by
  intro r
  have t:=Q_degree a h
  rw [r,natDegree_zero] at t
  contradiction

omit [CharZero K] in
theorem small (u v w : K) : (three u v w).natDegree ≤ 2 := by
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le (by simp) ?_)) ?_
  · exact natDegree_mul_le.trans (by simp)
  · exact natDegree_mul_le.trans (by simp)

omit [CharZero K] in
theorem separate (d : sep a b h) {z : K} (l : z^2+a^2=0)
    (r : (z+h)^2+b^2=0) : False := by
  apply d.2.2
  linear_combination 4*h^2*l + (h^2+b^2-a^2-2*h*z)*(r-l)

omit [CharZero K] in
lemma Q_deriv (a h : K) : derivative (Q a h)=2*(X+C h) := by
  rw [Q,map_add,derivative_C,derivative_pow,map_add,derivative_X,derivative_C]
  norm_num [map_ofNat]

lemma Q_simple (h : K) (n : a≠0) : simple (Q a h) := by
  intro t y
  have e : t+h≠0:=by
    intro w
    simp [Q,w,n] at y
  rw [Q_deriv]
  simp [e]

theorem product_simple (d : sep a b h) : simple (Q a 0 * Q b h) := by
  intro t y
  rw [derivative_mul,eval_add,eval_mul,eval_mul]
  rw [eval_mul] at y
  have z : eval t (Q a 0)=0 → eval t (Q b h)=0 → False:=by
    intro f g
    exact separate d (z:=t) (by simpa [Q] using f) (by simpa [Q] using g)
  rcases mul_eq_zero.mp y with e|e
  · rw [e,zero_mul,add_zero]
    exact mul_ne_zero (Q_simple 0 d.1 t e) (z e)
  rw [e,mul_zero,zero_add]
  exact mul_ne_zero (fun u=>z u e) (Q_simple h d.2.1 t e)

end
end Three.ExitQuartic
