import TurnRootRead

/-! A pair with constant product and a nonconstant sum bounded at infinity has two different kinds of poles. -/
namespace Three.TurnRoot
noncomputable section
open TurnField TurnProject IsoGlobal LineField ZPlane LogPole LinePole Locus Polynomial LineValue
variable {K E : Type*} [Field K] [Field E] {P : Point K E} {S : Subring E}
  {φ : K[X] →+* E} {a b : K} {x y u G w z : E}


theorem reciprocal (t : Parameter φ) (n : x≠0) (g : x ∈ φ.range) :
    bounded φ x⁻¹ := by
  obtain ⟨p,rfl⟩:=g
  have k:=(map_ne_zero_iff _ t.inj).mp n
  refine ⟨(1:K[X]).coeff p.natDegree/p.leadingCoeff,1,p,k,?_,by simp,?_⟩
  · rw [inv_mul_cancel₀ n,map_one]
  rw [div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr k)]

theorem finite_pole (t : Parameter φ) (f : bounded φ (x+y)) (n : x≠0)
    (r : x*y=φ (C b)) (j : ∀ c:K,φ (C c)∈S) (k : x+y∉S) :
    ∃ p:K[X], ∃ i:Prime p,x∉atPrime φ i := by
  by_contra! g
  have m:x∈φ.range:=Locus.polynomial t.inj (fraction_mem t x) g
  obtain ⟨v,l⟩:=reciprocal t n m
  have s:=l.mul (limit.scalar φ b)
  rw [←r,inv_mul_cancel_left₀ n] at s
  obtain ⟨a,h⟩:=f
  have e:=h.sub s
  rw [add_sub_cancel_right] at e
  obtain ⟨c,z⟩:=(show ∃ c:K,x=(φ.comp C) c from ⟨_,e.unique t.inj m⟩)
  have d:x⁻¹∈S:=by
    rw [z,←map_inv₀]
    exact j _
  apply k
  apply S.add_mem (show x∈S by rw [z];exact j _)
  have p:=S.mul_mem d (j b)
  rwa [←r,inv_mul_cancel_left₀ n] at p

end
end Three.TurnRoot
