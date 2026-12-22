import TurnGaloisTransfer

/-! A simultaneous shape solution cannot live in a finite Galois extension. -/
namespace Three.TurnGalois
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial TurnSum LineConjugates
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {k : ℝ →+* K} {α : ℝ} {β : E}
open scoped Classical
variable {J : Type*} [Field J] [Algebra J E] [FiniteDimensional J E]


omit [CharZero E] in
theorem bounds (k : ℝ →+* K) (l : 0<α) (g : k α*(γ-1)=8) :
    γ-1≠0 ∧ γ≠0 ∧ k α+80≠0 := by
  have n : γ-1≠0:=fun z=>by rw [z,mul_zero] at g;norm_num at g
  have a : k (α+8)≠0 := (map_ne_zero k).mpr (by positivity)
  have b : k (α+80)≠0 := (map_ne_zero k).mpr (by positivity)
  rw [map_add,map_ofNat] at a b
  refine ⟨n,?_,b⟩
  rintro rfl
  apply a
  linear_combination -g

theorem impossible [IsGalois J E] [IsAlgClosed K] (k : ℝ →+* K) (l : 0<α)
    (g : k α*(γ-1)=8) (t : TurnAway.Axis T S)
    (base : Base J j) (m : Param i R j) (f : ∀ c,D (i c)=0)
    (p : TurnShape.System D R w β (i (k α)) (i γ) (i T) (i S) (i h)) : False := by
  obtain ⟨F,n,r⟩:=orbit J w
  obtain ⟨y,x⟩:=two base m p.law p.step f r
  obtain ⟨n₀,n₁,n₂⟩:=bounds k l g
  exact TurnGlobal.impossible k α l g n (LinePlaces.charts m base.finite p.law p.step f) m
    ⟨companion base m f p r,t,n₀,n₁,n₂⟩ y x

end
end Three.TurnGalois
