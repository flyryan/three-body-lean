import ShapeFieldFinal

/-! Specialization of the first two derivatives works for the algebraic entries. -/
namespace Three.ShapeChart
noncomputable section
open Three RatioLocal SpacePlace SpaceRows SpaceJet ShapeRoot
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {V : ValuationSubring E} {C : SpaceRows.Row E} {α τ : Base V}

structure Data (G : Clock D s) (C : Row E) : Prop where
  α : At G C.α 0
  β : At G C.β 3
  γ : At G C.γ (-1)
  θ : At G C.θ 0
  K : At G C.K (-1)
  L : At G C.L (-1)
  p₂ : At G C.p₂ 12
  p₁ : At G C.p₁ 0
  p₀ : At G C.p₀ (-12)
  q₁ : At G C.q₁ (-6)
  q₀ : At G C.q₀ (-54)
  t₁ : At G C.t₁ (-2)
  t₀ : At G C.t₀ 12

lemma coefficient [CharZero E] (o : Origin G V) (v : Read V t τ) (i : At G x a)
    (u : Read V a α) : SpaceJet.Jet V D t 0 x α 0 0 := by
  refine ⟨⟨Term.plain (i.atPlace o u),?_⟩,?_⟩
  · simpa only [mul_zero] using (Term.plain (i.diff.atPlace o (Read.nil V))).bump v
  simpa only [mul_zero] using ((Term.plain (i.diff.diff.atPlace o (Read.nil V))).bump v).bump v

theorem table [CharZero E] (o : Origin G V) (v : Read V t τ) (j : Data G C) :
    Table V D t C := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact coefficient o v j.α (Read.nil V)
  · exact coefficient o v j.β (by simpa using Read.nat V 3)
  · exact coefficient o v j.γ (Read.one V).neg
  · exact coefficient o v j.θ (Read.nil V)
  · exact coefficient o v j.K (Read.one V).neg
  · exact coefficient o v j.L (Read.one V).neg
  · exact coefficient o v j.p₂ (by simpa using Read.nat V 12)
  · exact coefficient o v j.p₁ (Read.nil V)
  · exact coefficient o v j.p₀ (by simpa using (Read.nat V 12).neg)
  · exact coefficient o v j.q₁ (by simpa using (Read.nat V 6).neg)
  · exact coefficient o v j.q₀ (by simpa using (Read.nat V 54).neg)
  · exact coefficient o v j.t₁ (by simpa using (Read.nat V 2).neg)
  · exact coefficient o v j.t₀ (by simpa using Read.nat V 12)

theorem algebraic [CharZero E] {j : LineChart.FieldOf (LineFlex.constants G.law) →+* E}
    (q : Data G C) (m : SpaceRows.System C D r w x)
    (i : LinePolynomial.Param (LineFlex.constants G.law).subtype s j) :
    ZPlane.AlgebraicOver j r := by
  by_contra n
  obtain ⟨V,o,u⟩:=SpacePlace.specialize G i n
  let _ : CharZero (Base V):=o.charZero
  obtain ⟨t,τ,ω,z⟩:=SpaceJet.scale V w
  have c:=table o z.read q
  obtain ⟨χ,b⟩:=SpaceSlope.remaining c m.test z u
  obtain ⟨f,g,h⟩:=SpaceSlope.rates c z.read m (Term.plain u) (Term.byScale z.moving) b
  obtain ⟨f₁,g₁,h₁⟩:=SpaceSlope.second G.law c z.read m f g h
  exact SpaceJet.conflict G.law c z f₁ g₁ h₁ m.test rfl rfl rfl rfl rfl rfl

end
end Three.ShapeChart
