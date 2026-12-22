import SpaceLimitRead

/-! A vanishing weight would have a positive order and a strictly negative one. -/
namespace Three.SpaceLimit
noncomputable section
open Three RatioLocal SpaceRows SpaceMap SpaceLift LineValue LineTame LinePole
variable {E K F : Type} [Field E] [Field K] [Field F] {P : LineValue.Point K F}
  {s x y z r w u v a b c d e f t i j k p q h : F} {α β γ δ χ ρ φ ω : K}
  {D : E → E} {H : F → F} {C : SpaceRows.Row F} {ι : F →+* E} {W X : E}


theorem finite : SpacePivot.FiniteCase := by
  intro F K _ _ _ _ P z r w x H R a q h
  obtain ⟨ρ,ω,χ,j,k,v⟩:=SpaceBound.all a q h
  obtain ⟨f,g,u,t⟩:=read a.quiet q h j k v
  obtain ⟨rfl,rfl,b⟩:=SpaceRows.equilibrium f g u t
  obtain ⟨d,l,o⟩:=a.positive v h.active
  rw [ratio,h.third,mul_div_cancel_right₀ _ h.active] at o
  have p:=o.unique ((j.sub ((SpaceBound.two P).mul k)).sub (SpaceBound.three P))
  rcases b with i|i
  · have e : d=(-2:ℚ) := by
      have e:(d:K)= -2:=by rw [p,i];ring
      exact_mod_cast e
    rw [e] at l
    norm_num at l
  have e : d=(-4:ℚ) := by
    have e:(d:K)= -4:=by rw [p,i];ring
    exact_mod_cast e
  rw [e] at l
  norm_num at l

end
end Three.SpaceLimit
