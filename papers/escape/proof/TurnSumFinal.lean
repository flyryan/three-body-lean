import TurnSumPole

/-! The logarithmic and size readings at zero are taken on one and the same set. -/
namespace Three.TurnSum
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial TurnLocal
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {A B C I J M : ℕ} {p p' k k' : K}


theorem collect (g : Data P (logD D z) z) (s : Family P.i D z e γ T S h F) :
    ∃ A B C : ℕ, ∃ u : K, Origin P (logD D z) z F e γ T S A B C u := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨_,_,_,_,empty g.law⟩
  | @insert w G n ih =>
    have t:=shrink s (Finset.subset_insert w G)
    obtain ⟨A,B,C,u,j⟩:=ih t
    obtain ⟨β,v⟩:=single s g (Finset.mem_insert_self _ _)
    rcases TurnLocal.classify v with ⟨a,_,r⟩|r|⟨k,r⟩
    · exact ⟨_,_,_,_,ordinary g.law n j r⟩
    · exact ⟨_,_,_,_,vanishing g.law n j r⟩
    · exact ⟨_,_,_,_,extra n j g t v k r⟩

end
end Three.TurnSum
