import TurnTotalAdd

/-! The total inverse size and logarithmic measure use the same branches at infinity. -/
namespace Three.TurnTotal
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial TurnSum TurnEnd TurnFlat
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {A B C : ℕ}


theorem collect (g : Data P (logD (reverseD D R) R⁻¹) R⁻¹)
    (s : Family P.i D R e γ T S h F) :
    ∃ A B C : ℕ, ∃ u : K, Table P (logD D R) R⁻¹ F T A B C u := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨_,_,_,_,initial⟩
  | @insert w G n ih =>
    have t:=shrink s (Finset.subset_insert w G)
    obtain ⟨A,B,C,u,j⟩:=ih t
    obtain ⟨β,v⟩:=s.solves _ (Finset.mem_insert_self _ _)
    rcases TurnEnd.remote g v s.axis s.ng s.nores with ⟨k,r,f⟩|⟨r,a,_,_,f⟩|⟨k,r⟩
    · exact ⟨_,_,_,_,plain n j g k r f⟩
    · exact ⟨_,_,_,_,once n j r f⟩
    · exact ⟨_,_,_,_,four n j k r⟩

end
end Three.TurnTotal
