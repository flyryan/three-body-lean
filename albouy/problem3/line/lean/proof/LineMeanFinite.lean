import LineMeanParts

/-! The remaining part of the mean has a regular value above every finite point. -/
namespace Three.LineMean
noncomputable section
open ZPlane LogPole LineValue LineTame LineTrial LineAverage LineChart LinePolynomial LineBranch
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {D : E → E} {s z x : E} {i : K →+* E} {a b c r t : K}
  {F : Fin (n+1) → E} {w : ℚ} {j : FieldOf K →+* E}


omit [CharZero K] [CharZero E] in
theorem finite (p : Ends i D s a b c F w) :
    FiniteAt i s (part i s (avg F) (2*(b+c)) (LineWall.cap a c (w:K))) := by
  intro y
  by_cases e : y=0
  · subst y
    obtain ⟨P,rfl,h⟩ := p.side
    obtain ⟨_,k⟩ := h.mean
    exact ⟨P,rfl,h.localData.vanish,at_zero h.localData.nz h.localData.vanish k.start.reg _⟩
  by_cases g : 1+y=0
  · obtain ⟨P,rfl,h⟩ := p.far
    obtain ⟨_,k⟩ := h.mean
    have j : Value P s y := by
      rw [show y = -1 by linear_combination g]
      simpa using h.localData.vanish.sub P.one
    exact ⟨P,rfl,j,at_minus h.localData.nz h.localData.vanish k.start.reg _⟩
  obtain ⟨P,rfl,h,k⟩ := p.rest y e g
  refine ⟨P,rfl,h,?_⟩
  exact P.S.sub_mem (P.S.sub_mem (LineAverage.regular k)
    ((P.const _).div h e).reg) ((P.const _).div (P.one.add h) g).reg

omit [CharZero K] [CharZero E] in
theorem inverse (n : s≠0) (v : Value P s⁻¹ 0) : Value P (1+s)⁻¹ 0 := by
  have h := v.div (P.one.add v) (by simp)
  have t : 1+s ≠ 0 := by
    intro e
    have y := (P.one.add v).ne (by simp)
    apply y
    rw [show 1+s⁻¹=(1+s)/s by field_simp;ring,e,zero_div]
  rw [show s⁻¹/(1+s⁻¹)=(1+s)⁻¹ by
    rw [show 1+s⁻¹=(1+s)/s by field_simp;ring];field_simp] at h
  simpa using h

end
end Three.LineMean
