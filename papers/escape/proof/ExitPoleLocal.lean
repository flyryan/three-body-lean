import ExitAxisFinal

/-! In reduced form a rational solution cannot have a finite pole. -/
namespace Three.ExitPole
noncomputable section
open Polynomial ZPlane LogPole LinePole LineChart LinePolynomial 
variable {K : Type} [Field K] [CharZero K] {p q N P B : K[X]} {a : K} {j : ℕ}
  {E : Type} [Field E] {D : E → E} {x : E} {φ : K[X] →+* E} {ι : FieldOf K →+* E}


def simple (N : K[X]) := ∀ a : K, N.eval a = 0 → (derivative N).eval a ≠ 0

def equation (j : ℕ) (N P p q : K[X]) :=
  2*N*(derivative p*q-p*derivative q) - (j : K[X])*derivative N*p*q = 2*P*q^2

omit [CharZero K] in
lemma local_eq {u : K[X]} {k : ℕ} (e : equation j N P p q)
    (t : q=(X-C a)^(k+1)*u) :
    2*N*(derivative p*(X-C a)*u-p*((k+1:K[X])*u+(X-C a)*derivative u))
      -(j:K[X])*derivative N*p*(X-C a)*u=2*P*q*(X-C a)*u := by
  apply mul_left_cancel₀ (pow_ne_zero k (X_sub_C_ne_zero a))
  unfold equation at e
  rw [t,derivative_mul,derivative_pow,derivative_sub,derivative_X,derivative_C,
    Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,map_add,map_one,map_natCast,pow_succ] at e
  rw [t,pow_succ]
  linear_combination e

lemma simple_pole {u : K[X]} {k : ℕ} (s : simple N)
    (l : eval a p ≠ 0) (d : eval a u ≠ 0)
    (e : equation j N P p q) (t : q=(X-C a)^(k+1)*u) : False := by
  have b:=local_eq e t
  have r:=congrArg (Polynomial.eval a) b
  simp only [eval_sub,eval_add,eval_mul,eval_X,eval_C,eval_one,eval_natCast,eval_ofNat,
    sub_self,zero_mul,mul_zero,sub_zero,zero_sub,add_zero] at r
  have nz : (k:K)+1≠0 := by exact_mod_cast Nat.succ_ne_zero k
  have h : N.eval a=0:=by
    by_contra m
    exact mul_ne_zero (mul_ne_zero (by norm_num) m)
      (neg_ne_zero.mpr (mul_ne_zero l (mul_ne_zero nz d))) r
  obtain ⟨w,hw⟩:=dvd_iff_isRoot.mpr (show N.IsRoot a from h)
  have v : w.eval a≠0 := by
    have z:=s a h
    rw [hw,derivative_mul,derivative_sub,derivative_X,derivative_C] at z
    simpa using z
  have c : 2*w*(derivative p*(X-C a)*u-p*((k+1:K[X])*u+(X-C a)*derivative u))
      -(j:K[X])*derivative N*p*u=2*P*q*u := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero a)
    rw [hw] at b ⊢
    linear_combination b
  have y:=congrArg (Polynomial.eval a) c
  have z : eval a q=0:=by rw [t];simp
  have j' : eval a (derivative N) = w.eval a:=by rw [hw,derivative_mul];simp
  simp only [eval_sub,eval_add,eval_mul,eval_X,eval_C,eval_one,eval_natCast,eval_ofNat,
    z,j',sub_self,zero_mul,mul_zero,zero_sub,add_zero] at y
  have rj : (2:K)*((k:K)+1)+j ≠ 0 := by
    exact_mod_cast (by omega : 2*(k+1)+j≠0)
  apply mul_ne_zero (mul_ne_zero rj v) (mul_ne_zero l d)
  linear_combination -y

end
end Three.ExitPole
