import PhasePowerMonic

/-! The constant term records a positive multiple of the angular rate. -/
namespace Three.PhasePower
noncomputable section
open ZPlane LogPole LinePole LinePolynomial LineChart Polynomial
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {i : K →+* E} {j : LineChart.FieldOf K →+* E} {D : K → K} {F : E → E}
  {p q : K[X]} {x z w u v : E} {a b c r : K}


omit [CharZero K] [CharZero E] in
theorem power (l : Law F) (d : Law D) (h : ∀ t,F (i t)=i (D t))
    (s : F z=i a*z) (n : z≠0) (m : AlgebraicOver i z) :
    ∃ (j : ℕ) (b : K), 0<j ∧ b≠0 ∧ D b=j*a*b := by
  obtain ⟨p,g⟩:=LineMinimal.pick m
  refine ⟨p.natDegree,p.coeff 0,g.positive,g.last n,?_⟩
  have t:=entry d a p 0
  rw [vanish l d h s g,coeff_zero,Nat.cast_zero,zero_mul,mul_zero,add_zero] at t
  exact sub_eq_zero.mp t.symm

omit [CharZero E] in
theorem descend {V : Subfield E} (l : Law F) (r : Stable V.toSubring F)
    (u : x∈V) (s : F z=x*z) (n : z≠0) (m : AlgebraicOver V.subtype z) :
    ∃ (j : ℕ) (b : E), 0<j ∧ b≠0 ∧ b∈V ∧ F b=j*x*b := by
  have d : Law (LogPole.cut r : V → V):=cut_law l r
  obtain ⟨j,b,t,h,e⟩:=power (i:=V.subtype) (a:=⟨x,u⟩) l d (fun _=>rfl) s n m
  refine ⟨j,V.subtype b,t,(map_ne_zero V.subtype).mpr h,b.property,?_⟩
  have k:=congrArg V.subtype e
  rw [map_mul,map_mul,map_natCast] at k
  exact k

end
end Three.PhasePower
