import RightRadialPlace

/-! An algebraic constraint on the radial rate follows from the negative branch. -/
namespace Three.RightRadial
noncomputable section
open Three RatioLocal SpaceRows SpacePlace SpaceJet RightFit RightProject
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {H : E → E} {V : ValuationSubring E} {C : SpaceRows.Row E}
  {α β γ θ κ φ ρ ω χ ψ σ τ δ ξ ζ η ι μ : Base V} {n m : ℕ}


theorem algebraic [CharZero E] {j : LineChart.FieldOf (LineFlex.constants G.law) →+* E}
    (q : Fit G p C (RightMinus.negative E)) (e : RightNear.Step G H p)
    (m : SpaceRows.System C H r w x)
    (i : LinePolynomial.Param (LineFlex.constants G.law).subtype s j) :
    ZPlane.AlgebraicOver j r := by
  by_contra n
  obtain ⟨V,o,u⟩:=choice (G:=G) i n
  let _ : CharZero (Base V):=o.charZero
  obtain ⟨t,τ,ω,z⟩:=SpaceJet.scale V w
  have c:=RightProject.table o z.read e q
  obtain ⟨χ,b⟩:=RightProject.remaining c m.test z u
  obtain ⟨f,g,h⟩:=rates c z.read m (Term.plain u) (Term.byScale z.moving) b
  obtain ⟨f₁,g₁,h₁⟩:=second e.law c z.read m f g h
  obtain ⟨x₀,x₁,x₂⟩:=RightProject.readings e.law c z.read f₁ g₁ h₁ m.test
  obtain ⟨t₀,w₀⟩:=RightProject.exclude x₀ rfl rfl rfl rfl rfl rfl x₁ x₂
  exact (z.nz.resolve_left (not_not.mpr t₀)) w₀

end
end Three.RightRadial
