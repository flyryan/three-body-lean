import TurnGlobalBoth

/-! The two symmetric functions of nonempty solution data cannot both be rational. -/
namespace Three.TurnGlobal
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial TurnSum TurnTotal TurnFinite
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {k : ℝ →+* K} {α : ℝ} {A B C I J M : ℕ}
open scoped Classical


theorem impossible [IsAlgClosed K] (k : ℝ →+* K) (α : ℝ) (l : 0<α)
    (g : k α*(γ-1)=8) (n : F.Nonempty) (c : Charts i D R) (m : Param i R j)
    (s : Family i D R (k α) γ T S h F) (y : logs (logD D R) F∈j.fieldRange)
    (x : total F∈j.fieldRange) : False := by
  obtain ⟨p,r,t⟩:=TurnFinite.regular s m c y x
  obtain ⟨P,rfl,z₀⟩:=c.place 0
  simp only [map_zero,sub_zero] at z₀
  obtain ⟨P₁,v,z₁⟩:=c.back
  obtain ⟨A,B,C,u,y₀⟩:=TurnSum.collect z₀ s
  obtain ⟨I,J,M,d,y₁⟩:=TurnTotal.collect z₁ (by rw [v];exact s :
    Family P₁.i D R (k α) γ T S h F)
  exact both m g s.axis l n y x p r t z₀ y₀ v z₁ y₁

end
end Three.TurnGlobal
