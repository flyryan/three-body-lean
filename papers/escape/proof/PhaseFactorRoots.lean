import PhaseFactorMultiplicity

/-! Every nonconstant Darboux factor is a velocity monomial when all nonzero roots are transverse. -/
namespace Three.PhaseFactor
noncomputable section
open ZPlane LogPole LinePole LinePolynomial LineChart Polynomial PhaseField
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {i : K →+* E} {j : LineChart.FieldOf K →+* E} {D : K → K} {F : E → E}
  {p q : K[X]} {x z w u v : E} {a b c r : K}


omit [CharZero E] in
theorem roots (m : Flow i j x F) (s : Transverse i j x F)
    (n : p≠0) (h : F (polyMap j p)=polyMap j p*polyMap j q)
    (r : K) (g : p.IsRoot r) : r=0 := by
  by_contra k
  obtain ⟨v,e,b⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd p n r
  have t : p.rootMultiplicity r≠0:=by
    intro z
    rw [z,pow_zero,one_mul] at e
    exact b (e ▸ dvd_iff_isRoot.mpr g)
  obtain ⟨d,y⟩:=Nat.exists_eq_succ_of_ne_zero t
  rw [e,y,map_mul,map_pow,map_sub,m.par.X,m.par.const] at h
  exact test m s k (fun g=>b (dvd_iff_isRoot.mpr g)) h

omit [CharZero E] in
theorem mono [IsAlgClosed K] (m : Flow i j x F) (s : Transverse i j x F)
    (n : p≠0) (h : F (polyMap j p)=polyMap j p*polyMap j q) :
    ∃ (b : K) (l : ℕ), b≠0 ∧ p=X^l*C b := by
  obtain ⟨v,e,b⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd p n 0
  have z : v.degree=0:=by
    by_contra k
    obtain ⟨r,t⟩:=IsAlgClosed.exists_root v k
    have y : p.IsRoot r:=by
      rw [e,IsRoot,eval_mul,show eval r v=0 from t,mul_zero]
    exact b (dvd_iff_isRoot.mpr ((roots m s n h r y) ▸ t))
  have a:=eq_C_of_degree_eq_zero z
  have nz : v.coeff 0≠0:=fun k=>b (a.symm ▸ (by rw [k,map_zero];exact dvd_zero _))
  refine ⟨_,rootMultiplicity 0 p,nz,?_⟩
  rw [map_zero,sub_zero,a] at e
  exact e

end
end Three.PhaseFactor
