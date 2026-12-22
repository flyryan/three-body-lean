import RightEigenOther

/-! No local solution with the designated coefficient expansions. -/
namespace Three.RightEigen
noncomputable section
open Three RatioLocal SpaceRows SpaceMap LineValue LineTame LinePole RightMass RightGerm SpaceBound RightScale
variable {E K F : Type} [Field E] [Field K] [Field F] {P : LineValue.Point K F}
  {s x y z r w u v a b c d e f t i j k p q h : F} {A B α β γ δ χ ρ φ ω κ τ : K}
  {D : E → E} {H : F → F} {C : SpaceRows.Row F} {ι : F →+* E} {W X : E}


theorem impossible [CharZero K] [CharZero F] (u₀ : LineTame.Data P H z)
    (q₀ : RightGerm.Table P z C A B) (g : Allowed A B)
    (m : SpaceRows.System C H r w x) : False := by
  obtain ⟨i₁,j₁,_,y₁,k₁,b₁⟩:=RightValue.residual u₀ q₀ g m
  obtain ⟨t,α,γ,δ,p₀⟩:=RightScale.choose u₀ m.active b₁ r
  obtain ⟨β,v₀,h₁⟩:=RightScale.linear y₁ q₀ i₁ m.test p₀
  exact RightScale.eigen k₁ p₀.nonzero h₁ (radial_rate u₀ q₀ m j₁ p₀ v₀)
    (other u₀ q₀ m i₁ j₁ p₀ v₀) (weight_rate u₀ m i₁ j₁ p₀)

end
end Three.RightEigen
