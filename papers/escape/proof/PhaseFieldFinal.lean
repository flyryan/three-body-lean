import PhaseFieldFraction

/-! Each of the numerator and denominator must have polynomial logarithmic derivative. -/
namespace Three.PhaseField
noncomputable section
open ZPlane LogPole LinePole LinePolynomial LineChart Polynomial
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {i : K →+* E} {j : LineChart.FieldOf K →+* E} {D : K → K} {F : E → E}
  {p q : K[X]} {x z w u v : E} {a b c r : K}


omit [CharZero K] [CharZero E] in
theorem Flow.factors (m : Flow i j x F) (y : z∈j.fieldRange)
    (n : z≠0) (h : F z=i a*x*z) :
    ∃ p q r t : K[X], p≠0 ∧ q≠0 ∧
      F (polyMap j p)=polyMap j p*polyMap j r ∧
      F (polyMap j q)=polyMap j q*polyMap j t ∧
      polyMap j r-polyMap j t=i a*x := by
  obtain ⟨p,q,w,c,k⟩:=LinePolynomial.cover j y
  have o:=outside j w
  have v : polyMap j p≠0:= k ▸ mul_ne_zero o n
  have e:=congrArg F k
  rw [prodD m.law,h] at e
  have left : F (polyMap j p)*polyMap j q=polyMap j p*
      (F (polyMap j q)+polyMap j (C a*X)*polyMap j q):=by
    rw [map_mul,m.par.const,m.par.X,←e,←k]
    ring
  obtain ⟨r,g⟩:=m.separate c left
  obtain ⟨t,b⟩:=m.separate (g:=-(C a*X)) c.symm (by rw [map_neg];linear_combination -left)
  refine ⟨p,q,r,t,fun u=>v (by rw [u,map_zero]),w,g,b,?_⟩
  rw [b,g,map_mul,m.par.const,m.par.X] at left
  apply mul_left_cancel₀ (mul_ne_zero v o)
  linear_combination left

end
end Three.PhaseField
