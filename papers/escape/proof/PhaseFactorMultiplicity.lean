import PhaseFieldFinal

/-! A repeated root can be tested after canceling one fewer copy of the linear factor. -/
namespace Three.PhaseFactor
noncomputable section
open ZPlane LogPole LinePole LinePolynomial LineChart Polynomial PhaseField
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {i : K →+* E} {j : LineChart.FieldOf K →+* E} {D : K → K} {F : E → E}
  {p q : K[X]} {x z w u v : E} {a b c r : K}


omit [CharZero E] in
theorem peel (l : Law F) {n : ℕ} (a : x≠0)
    (k : F (x^(n+1)*z)=(x^(n+1)*z)*w) :
    (n+1:E)*F x*z=x*(z*w-F z) := by
  rw [prodD l,powerD l,pow_succ] at k
  apply mul_left_cancel₀ (pow_ne_zero n a)
  linear_combination k

omit [CharZero K] [CharZero E] in
theorem linear_ne (m : Param i x j) (a : K) : x-i a≠0 := by
  have k:=outside j (prime_X_sub_C a).ne_zero
  rwa [map_sub,m.X,m.const] at k

omit [CharZero E] in
theorem test (m : Flow i j x F) (s : Transverse i j x F)
    (a₀ : a≠0) (f : p.eval a≠0) {n : ℕ}
    (k : F ((x-i a)^(n+1)*polyMap j p)=(x-i a)^(n+1)*polyMap j p*polyMap j q) :
    False := by
  obtain ⟨b,g,t⟩:=s a a₀
  obtain ⟨r,v⟩:=m.poly p
  have h:=peel m.law (linear_ne m.par _) k
  have e : (n+1:K[X])*b*p=(X-C a)*(p*q-r):=by
    apply PhaseField.inj j
    rw [map_mul,map_mul,map_add,map_natCast,map_one,g,map_mul,map_sub,m.par.X,m.par.const,
      map_sub,map_mul,v,h]
  have l:=congrArg (eval a) e
  simp only [eval_mul,eval_add,eval_natCast,eval_one,eval_sub,eval_X,eval_C,sub_self,zero_mul] at l
  exact (mul_ne_zero (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n) t) f) l

end
end Three.PhaseFactor
