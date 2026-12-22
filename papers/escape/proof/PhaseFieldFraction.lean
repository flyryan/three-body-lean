import PhaseFieldChart

/-! Stability under differentiation and separation of factors in reduced fractions. -/
namespace Three.PhaseField
noncomputable section
open ZPlane LogPole LinePole LinePolynomial LineChart Polynomial
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {i : K →+* E} {j : LineChart.FieldOf K →+* E} {D : K → K} {F : E → E}
  {p q : K[X]} {x z w u v : E} {a b c r : K}


omit [CharZero K] [CharZero E] in
lemma inside (j : FieldOf K →+* E) (p : K[X]) : polyMap j p∈j.fieldRange :=
  ⟨put K p,rfl⟩

omit [CharZero K] [CharZero E] in
lemma outside (j : FieldOf K →+* E) (h : q≠0) : polyMap j q≠0 :=
  (map_ne_zero_iff _ (inj j)).mpr h

omit [CharZero K] [CharZero E] in
theorem Flow.stable (m : Flow i j x F) : Stable j.fieldRange.toSubring F := by
  intro z hz
  obtain ⟨p,q,n,_,h⟩:=LinePolynomial.cover j hz
  have eq:=congrArg F h
  rw [prodD m.law] at eq
  obtain ⟨s,a⟩:=m.poly p
  obtain ⟨r,b⟩:=m.poly q
  have y : F z=(polyMap j s-polyMap j r*z)/polyMap j q:=by
    rw [a,b,eq_div_iff (outside j n)]
    linear_combination eq
  rw [y]
  exact j.fieldRange.div_mem (j.fieldRange.sub_mem (inside j s)
    (j.fieldRange.mul_mem (inside j r) hz)) (inside j q)

omit [CharZero K] [CharZero E] in
theorem Flow.separate (m : Flow i j x F) {g : K[X]} (c : IsRelPrime p q)
    (n : F (polyMap j p)*polyMap j q=polyMap j p*
      (F (polyMap j q)+polyMap j g*polyMap j q)) :
    ∃ a : K[X], F (polyMap j p)=polyMap j p*polyMap j a := by
  obtain ⟨d,v⟩:=m.poly p
  obtain ⟨s,u⟩:=m.poly q
  have h : p∣d*q:=by
    refine ⟨s+g*q,inj j ?_⟩
    rw [map_mul,map_mul,map_add,map_mul,v,u,n]
  obtain ⟨a,rfl⟩:=c.dvd_of_dvd_mul_right h
  exact ⟨a,v.symm.trans (map_mul _ _ _)⟩

end
end Three.PhaseField
