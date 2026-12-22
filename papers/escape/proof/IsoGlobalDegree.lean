import IsoGlobalFinite

/-! The logarithmic derivative times the parameter has finite value at infinity. -/
namespace Three.IsoGlobal
noncomputable section
open IsoResidue LinePole LogPole LineField Locus Polynomial ZPlane
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K}
  {p : K[X]} {x y A H L : E} {N : ℕ} {c : ℕ → E} {a b : K} {S : Subring E}


variable (t : LineField.Chart φ D Z δ)
include t
omit [CharZero K] [CharZero E] in
theorem log_poly (v : p ≠ 0) :
    ∃ a : K, LineField.limit φ (φ X*ratio D (φ p)) a := by
  let f:=X*derivative p
  refine ⟨f.coeff p.natDegree/p.leadingCoeff,f,p,v,?_,?_,
    (div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr v)).symm⟩
  · dsimp [f]
    rw [ratio,t.var,mul_assoc,div_mul_cancel₀ _ ((map_ne_zero_iff _ t.inj).mpr v),map_mul]
  by_cases s : p.natDegree=0
  · have u : derivative p = 0 := by rw [eq_C_of_natDegree_eq_zero s,derivative_C]
    simp [f,u]
  exact natDegree_mul_le.trans (by rw [natDegree_X];have h:=natDegree_derivative_lt s;omega)

omit [CharZero K] [CharZero E] in
theorem log_frac (v : x ≠ 0) : ∃ a : K, LineField.limit φ (φ X * ratio D x) a := by
  obtain ⟨p,q,n,e⟩ := t.cover x
  have i := (map_ne_zero_iff _ t.inj).mp n
  have b := (map_ne_zero_iff _ t.inj).mp (show φ p ≠ 0 by rw [←e];exact mul_ne_zero v n)
  obtain ⟨r,g⟩:=log_poly t b
  obtain ⟨s,u⟩:=log_poly t i
  have w := g.sub u
  rw [←e,LinePole.product t.dx v n,mul_add,add_sub_cancel_right] at w
  exact ⟨r-s,w⟩
end
end Three.IsoGlobal
