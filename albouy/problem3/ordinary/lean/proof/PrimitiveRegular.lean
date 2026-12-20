import PrimitiveConstant

/-! Constant slopes giving two distinct simple roots of a squared distance. -/
namespace Three.Primitive
noncomputable section
open ZPlane ZPlane.Body Charted Divisor Parity Polynomial
variable {K k : Type*} [Field K] [Field k] [CharZero K] {ι : k →+* K}
    {P : Body K} {p : MvPolynomial (Fin 4) k} {D : K → K} {F : K[X] → K[X]}
    {G H : K[X]} {x y z u : K} {i j : Fin 3} {σ : Fin 3 → K →+* K}


omit [CharZero K] in
lemma linear (a b : K) (n : a=0 → b≠0) : C a+C b*X≠(0 : K[X]) := by
  intro h
  have e := congrArg (eval 0) h
  have t := congrArg (eval 1) h
  simp only [eval_add,eval_C,eval_mul,eval_X,mul_zero,add_zero,eval_zero] at e
  simp only [eval_add,eval_C,eval_mul,eval_X,mul_one,e,zero_add,eval_zero] at t
  exact n e t

variable (M : P.Model ι.range)
include M

lemma separate (z : K) (i : Fin 3) : P.collision z i i≠0 := by
  intro e
  apply M.nonsquare i i (2*P.A i i*z+P.B i i)
  rw [P.expansion] at e
  rw [ZPlane.Body.discriminant]
  linear_combination -4*P.A i i*e

lemma usable (n : G≠0) (i : Fin 3) :
    ∃ z∈ι.range, G.eval z≠0 ∧ P.u z i≠0 ∧ P.v z i≠0 ∧
      ∃ D, P.Ray z D ∧ (∀ v∈ι.range, D v=0) := by
  have a := linear (P.a i) (P.b i) (fun e t => M.dot i i (by simp [dot,e,t]))
  have b := linear (P.b i) (-P.a i)
    (fun e => neg_ne_zero.mpr (fun t => M.dot i i (by simp [dot,e,t])))
  have t := linear P.r (-P.x) (fun _ => neg_ne_zero.mpr M.good.xx)
  have s := linear P.y P.d (fun _ => M.good.dd)
  obtain ⟨z,w,v,D,l,c,_⟩ := Transverse.found M (MvPolynomial.prime_X (i:=(0:Fin 4)))
    (mul_ne_zero n (mul_ne_zero (mul_ne_zero a t) (mul_ne_zero b s)))
  simp only [eval_mul,eval_add,eval_C,eval_X,mul_ne_zero_iff] at v
  refine ⟨z,w,v.1,?_,?_,D,l,c⟩
  · apply mul_ne_zero v.2.1.1
    simpa only [ZPlane.Body.t,neg_mul,mul_comm P.x,sub_eq_add_neg] using v.2.1.2
  · apply mul_ne_zero
    · simpa only [m,neg_mul,sub_eq_add_neg] using v.2.2.1
    · simpa only [ZPlane.Body.s,mul_comm P.d] using v.2.2.2

end
end Three.Primitive
