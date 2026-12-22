import TurnLeadingRows

/-! Exclude all intermediate rational orders and read off the first integer coefficients. -/
namespace Three.TurnLeading
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K} {W : E} {n : ℕ} {l i j : K}


theorem coefficients (u : Data P H z) (a : Value P x 0) (b : Value P y 0)
    (test : ∀ (W : E) (q : ℚ) (i j : K), 0<q → q<n → W≠0 →
      Value P (z^n/W) 0 → Read P H W x q i → Read P H W y q j → i=0 ∧ j=0) :
    ∃ i j : K, Read P H (z^n) x n i ∧ Read P H (z^n) y n j := by
  obtain ⟨r,s⟩:=bound u a b test
  obtain ⟨i,k⟩:=u.full _ r
  obtain ⟨j,t⟩:=u.full _ s
  exact ⟨i,j,(powers u n).read u k,(powers u n).read u t⟩

theorem coefficient (u : Data P H z) (a : Value P x 0)
    (test : ∀ (W : E) (q : ℚ), 0<q → q<n → W≠0 →
      Value P (z^n/W) 0 → Read P H W x q 1 → False) :
    ∃ i : K, Read P H (z^n) x n i := by
  obtain ⟨i,k⟩:=u.full _ (one_bound u a test)
  exact ⟨i,(powers u n).read u k⟩

omit [CharZero K] [CharZero E] in
theorem self (w : W≠0) (P : LineValue.Point K E) :
    Value P (W/W) 1 := by rw [div_self w]; exact P.one

end
end Three.TurnLeading
