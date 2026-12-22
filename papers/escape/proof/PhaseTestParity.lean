import PhaseFactorFinal

/-! An odd linear polynomial cannot equal a difference of two even quadratics. -/
namespace Three.PhaseTest
noncomputable section
open ZPlane LogPole LinePole LinePolynomial LineChart Polynomial PhaseField
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {i : K →+* E} {j : LineChart.FieldOf K →+* E} {D : K → K} {F : E → E}
  {p q : K[X]} {x z w u v : E} {a b c r : K}


omit [CharZero K] [CharZero E] in
theorem parity (m : Param i x j) (f : PhaseField.Even i x z)
    (g : PhaseField.Even i x w) (h : z-w=i a*x) : a=0 := by
  obtain ⟨b,c,rfl⟩:=f
  obtain ⟨d,e,rfl⟩:=g
  have t : (C b+C c*X^2)-(C d+C e*X^2)=C a*X:=by
    apply PhaseField.inj j
    simp only [map_add,map_sub,map_mul,map_pow,m.const,m.X]
    exact h
  have u:=congrArg (fun p : K[X]=>p.coeff 1) t
  simpa [coeff_C_mul,coeff_X_pow] using u.symm

omit [CharZero E] in
theorem rational [IsAlgClosed K] (m : Flow i j x F) (s : Transverse i j x F)
    (y : z∈j.fieldRange) (n : z≠0) (h : F z=i a*x*z) : a=0 := by
  obtain ⟨p,q,r,t,v,b,u,w,l⟩:=m.factors y n h
  exact parity m.par (PhaseFactor.even m s v u) (PhaseFactor.even m s b w) l

end
end Three.PhaseTest
