import LineIdentityOuter

/-! Both free coefficients of the mean are shared by all three local balances. -/
namespace Three.LineIdentity
noncomputable section
open ZPlane LogPole LineValue LineTame LineTrial LineAverage LineChart LinePolynomial LineBranch LineMean
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {D : E → E} {s z x : E} {i : K →+* E} {a b c U V : K}
  {F : Fin (n+1) → E} {w : ℚ} {j : FieldOf K →+* E}


theorem forced (r : Ends i D s a b c F w) (h : Weights a b c)
    (m : avg F = form i s a b c (w:K) U V) :
    LineWall.Means a b c (w:K) U V := by
  constructor
  · obtain ⟨P,rfl,t⟩ := r.side
    exact first t m h.bc
  · obtain ⟨P,rfl,t⟩ := r.reverse
    exact back t m h.ab
  obtain ⟨P,rfl,t⟩ := r.far
  exact outer t m h.ac

theorem simultaneous [IsAlgClosed K] {X A : Fin (n+1) → E}
    (r : ListEq i D s a b c X A F) (t : Charts i D s) (h : Weights a b c)
    (m : Param i s j) (v : avg F∈j.fieldRange) :
    ∃ (w : ℚ) (U V : K), Ends i D s a b c F w ∧
      avg F=form i s a b c (w:K) U V ∧ LineWall.Means a b c (w:K) U V := by
  obtain ⟨w,u⟩ := r.ends t h
  obtain ⟨U,V,e⟩ := LineMean.formula u m v
  exact ⟨w,U,V,u,e,forced u h e⟩

end
end Three.LineIdentity
