import TurnReadSum

/-! The logarithmic scale derivative recovers the degree when the reduced coefficients exist. -/
namespace Three.TurnRead
noncomputable section
open TurnField LineField ZPlane LogPole LinePole Locus Polynomial LineValue LineChart
variable {K E : Type*} [Field K] [Field E] {P : Point (FieldOf K) E}
  {φ ψ : (FieldOf K)[X] →+* E} {D Z : E → E} {d δ : FieldOf K → FieldOf K}
  {p : (FieldOf K)[X]} {b : FieldOf K} {x y A : E} {a r : K}


theorem degree (k : Value P (ψ X) (coordinate K)) (m : p.Monic)
    (h : ∀ i : ℕ, i ≤ p.natDegree → ∃ u, Value P (ψ (C (p.coeff i))) (scalar K u))
    (e : Z (ψ p) = ψ (X*derivative p)) :
    Reads P (ratio Z (ψ p)) (p.natDegree:K) := by
  obtain ⟨Q,v,d,c⟩:=top k (le_refl _) h
  rw [coeff_natDegree,m.leadingCoeff,map_one,map_one] at c
  have j : Q.coeff p.natDegree=1 := by
    apply (scalar K).injective
    rw [map_one]
    exact c.unique P.one
  have eq:=natDegree_eq_of_le_of_coeff_ne_zero d (show Q.coeff p.natDegree≠0 by rw [j];exact one_ne_zero)
  have t : Q ≠ 0 := fun e=>one_ne_zero (j.symm.trans (by rw [e,coeff_zero]))
  have s : (X*derivative p).natDegree ≤ p.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i l
    rw [TurnMonic.weighted,coeff_eq_zero_of_natDegree_lt l,zero_mul]
  obtain ⟨B,b,l,u⟩:=top k s (fun i x => by
    obtain ⟨g,m⟩:=h i x
    refine ⟨g*(i:K),?_⟩
    rw [TurnMonic.weighted,map_mul,map_mul,map_natCast,map_natCast,map_mul,map_natCast]
    exact m.mul (P.nat i))
  rw [TurnMonic.weighted,coeff_natDegree,m.leadingCoeff,one_mul,map_natCast,map_natCast] at u
  have f : B.coeff p.natDegree=(p.natDegree:K) := by
    apply (scalar K).injective
    rw [map_natCast]
    exact u.unique (P.nat _)
  have nz:=(map_ne_zero_iff _ (parameter K).inj).mpr t
  rw [ratio,e]
  refine ⟨_,b.div v nz,B,Q,t,div_mul_cancel₀ _ nz,by rwa [eq],?_⟩
  rw [←coeff_natDegree,eq,j,f,mul_one]

end
end Three.TurnRead
