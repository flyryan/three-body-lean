import PhaseTestParity

/-! A nonzero angular rate forces transcendence over the rational velocity field. -/
namespace Three.PhaseTest
noncomputable section
open ZPlane LogPole LinePole LinePolynomial LineChart Polynomial PhaseField
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {i : K →+* E} {j : LineChart.FieldOf K →+* E} {D : K → K} {F : E → E}
  {p q : K[X]} {x z w u v : E} {a b c r : K}


omit [CharZero E] in
theorem transcendental [IsAlgClosed K] (m : Flow i j x F) (s : Transverse i j x F)
    (b : a≠0) (n : z≠0) (h : F z=i a*x*z) : ¬AlgebraicOver j.fieldRange.subtype z := by
  intro t
  have y : i a*x∈j.fieldRange:=j.fieldRange.mul_mem ⟨_,m.par.base a⟩ ⟨_,m.par.var⟩
  obtain ⟨k,u,v,f,c,e⟩:=PhasePower.descend m.law m.stable y h n t
  have g : F u=i (k*a)*x*u:=by rw [map_mul,map_natCast,e];ring
  exact mul_ne_zero (by exact_mod_cast v.ne') b (rational m s c f g)

theorem vary [IsAlgClosed K] (m : Flow i j x F) (s : Transverse i j x F)
    (b : a≠0) (n : z≠0) (h : F z=i a*x*z) :
    ∃ W, Law W ∧ (∀ r,W (i r)=0) ∧ W x=0 ∧ W z=1 := by
  obtain ⟨W,l,t,v⟩:=LineKinetic.vary (transcendental m s b n h)
  exact ⟨W,l,fun r=>t ⟨_,⟨_,m.par.base r⟩⟩,t ⟨_,⟨_,m.par.var⟩⟩,v⟩

end
end Three.PhaseTest
