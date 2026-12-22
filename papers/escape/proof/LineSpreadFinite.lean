import LineSpreadBasic

/-! All finite poles disappear after the leading terms become common. -/
namespace Three.LineSpread
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineTrial LineAverage LineChart LinePolynomial LineBranch LineMean LineBalance
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {D H : E → E} {s z : E} {i : K →+* E} {a b c d e f : K}
  {F X A : Fin (n+1) → E} {j : FieldOf K →+* E}


omit [CharZero K] in
theorem finite (p : Ends i D s a b c F 0) : FiniteAt i s (spread F) := by
  intro y
  by_cases h : y=0
  · subst y
    obtain ⟨P,rfl,u⟩ := p.side
    exact ⟨P,rfl,u.localData.vanish,bounded u.bound u.localData.nz⟩
  by_cases g : 1+y=0
  · obtain ⟨P,rfl,u⟩ := p.far
    have v : Value P s y := by
      rw [show y = -1 by linear_combination g]
      simpa using u.localData.vanish.sub P.one
    exact ⟨P,rfl,v,bounded (u.bound rfl) u.localData.nz⟩
  obtain ⟨P,rfl,h,k⟩ := p.rest y h g
  exact ⟨P,rfl,h,regular k⟩

omit [CharZero K] in
theorem quadratic [IsAlgClosed K] (p : Ends i D s a b c F 0)
    (m : Param i s j) (u : spread F∈j.fieldRange) :
    ∃ d e f : K, spread F=i d+i e*s+i f*s^2 := by
  obtain ⟨P,rfl,h⟩ := p.reverse
  have n : s≠0 := by simpa using h.localData.nz
  have y := bounded h.bound h.localData.nz
  rw [inverse] at y
  obtain ⟨f,e,d,v⟩ := m.quadratic n rfl h.localData.vanish u (finite p) y
  exact ⟨d,e,f,by rw [v];ring⟩

end
end Three.LineSpread
