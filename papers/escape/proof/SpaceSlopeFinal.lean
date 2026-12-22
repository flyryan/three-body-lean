import SpaceSlopeSeconds

/-! The normalized radial rate is algebraic over the rational shape field. -/
namespace Three.SpaceSlope
noncomputable section
open Three RatioLocal SpaceRows SpacePlace SpaceJet
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {V : ValuationSubring E} {C : SpaceRows.Row E}
  {α β γ θ κ φ ρ ω χ ψ σ τ δ ξ ζ η ι μ : Base V} {n m : ℕ}


theorem algebraic [CharZero E] {j : LineChart.FieldOf (LineFlex.constants G.law) →+* E}
    (q : SpaceRows.Chart G C) (m : SpaceRows.System C D r w x)
    (i : LinePolynomial.Param (LineFlex.constants G.law).subtype s j) :
    ZPlane.AlgebraicOver j r := by
  by_contra n
  obtain ⟨V,o,u⟩:=SpacePlace.specialize G i n
  let _ : CharZero (Base V):=o.charZero
  obtain ⟨t,τ,ω,z⟩:=SpaceJet.scale V w
  have c:=SpaceJet.table o z.read q
  obtain ⟨χ,b⟩:=remaining c m.test z u
  obtain ⟨f,g,h⟩:=rates c z.read m (Term.plain u) (Term.byScale z.moving) b
  obtain ⟨f₁,g₁,h₁⟩:=second G.law c z.read m f g h
  exact SpaceJet.conflict G.law c z f₁ g₁ h₁ m.test rfl rfl rfl rfl rfl rfl

end
end Three.SpaceSlope
