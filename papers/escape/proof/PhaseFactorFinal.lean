import PhaseFactorRoots

/-! The remaining logarithmic derivative is even in the free velocity. -/
namespace Three.PhaseFactor
noncomputable section
open ZPlane LogPole LinePole LinePolynomial LineChart Polynomial PhaseField
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {i : K →+* E} {j : LineChart.FieldOf K →+* E} {D : K → K} {F : E → E}
  {p q : K[X]} {x z w u v : E} {a b c r : K}


omit [CharZero E] in
theorem even [IsAlgClosed K] (m : Flow i j x F) (s : Transverse i j x F)
    (n : p≠0) (h : F (polyMap j p)=polyMap j p*polyMap j q) :
    PhaseField.Even i x (polyMap j q) := by
  have nx : x≠0:=by simpa using linear_ne m.par 0
  obtain ⟨b,k,nb,y⟩:=mono m s n h
  have v : i b≠0:=(map_ne_zero i).mpr nb
  have r : ratio F (polyMap j p)=polyMap j q:=by
    rw [ratio,h,mul_comm (polyMap j p),mul_div_cancel_right₀ _ (outside j n)]
  obtain ⟨a,t⟩:=m.speed
  obtain ⟨c,d,g⟩:=m.coeff b
  rw [←r,y,map_mul,map_pow,m.par.X,m.par.const,product m.law (pow_ne_zero k nx) v,
    power m.law nx,ratio,t,mul_div_cancel_right₀ _ nx,ratio,g]
  refine ⟨k*a+c/b,d/b,?_⟩
  rw [map_add,map_mul,map_natCast,map_div₀,map_div₀]
  field_simp
  ring

end
end Three.PhaseFactor
