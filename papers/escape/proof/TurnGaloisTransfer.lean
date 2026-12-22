import TurnGaloisDistinct

/-! The companion and the logarithmic derivative are transported by the same automorphism. -/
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


omit [CharZero K] in
theorem companion (base : Base J j) (m : Param i R j) (f : ∀ c,D (i c)=0)
    (p : TurnShape.System D R w β (i e) (i γ) (i T) (i S) (i h))
    (c : Complete J w F) : Solutions i D R e γ T S h F := by
  intro x n
  obtain ⟨σ,rfl⟩:=(c x).mp n
  have s:=(mapped σ.toRingEquiv.toRingHom p.law p.law
    (LineConjugates.commute base m p.law p.step f σ)).mpr p
  change TurnShape.System D (σ R) (σ w) (σ β) (σ (i e)) (σ (i γ))
    (σ (i T)) (σ (i S)) (σ (i h)) at s
  have a (t : K) : σ (i t)=i t:=base.fixed σ ⟨_,m.base t⟩
  rw [base.fixed σ (x:=R) ⟨_,m.var⟩,a,a,a,a,a] at s
  exact ⟨_,s⟩

omit [CharZero K] in
theorem two [IsGalois J E] (base : Base J j) (m : Param i R j)
    (l : Law D) (d : D R=1) (f : ∀ c,D (i c)=0) (c : Complete J w F) :
    logs (logD D R) F∈j.fieldRange ∧ total F∈j.fieldRange := by
  refine ⟨rational base c (ratio (logD D R)) ?_,rational base c (fun x=>x) (fun _ _=>rfl)⟩
  intro σ x
  rw [ratio,ratio,logD,logD,map_div₀,map_mul,
    base.fixed σ (x:=R) ⟨_,m.var⟩,LineConjugates.commute base m l d f]

end
end Three.TurnGalois
