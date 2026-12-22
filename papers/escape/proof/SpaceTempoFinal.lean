import SpaceTempoWeight

/-! A moving cosine supplies every clock assumption. -/
namespace Three.SpaceTempo
noncomputable section
open Three RatioLocal SpaceRows SpaceForm SpaceGravity RatioMotion RatioForces SpaceSpeeds 
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {X Y V₁ V₂ : V E}


theorem physical (p₀ : Parameters D k u v L) (m : Motion D X Y V₁ V₂ a b e d r c)
    (n : u+v≠0) (t : s^2+2*L*c=1+L^2) (z : s≠0) (i : D c≠0) :
    Frame D (RatioForces.logD D c L s) r (elapsed D c L s)
      ((RatioForces.logD D c L s r)/r)
      (stretch (RatioForces.logD D c L s) r (elapsed D c L s))
      (gravity r s (elapsed D c L s) (u+v)) c (eta L s) := by
  have g:=p₀.axis m.law t i z
  have p:=p₀.transfer s c
  have v₂:=p₀.change g
  have a:=v₂.nz
  have h:RatioForces.logD D c L s c=eta L s:=by
    rw [RatioForces.logD,cosine,inv_mul_cancel₀ i,mul_one]
  have y:RatioForces.logD D c L s (u+v)=0:=by rw [g.law.add,p.first,p.second,zero_add]
  refine construct g.law g m.size h v₂.step a n y (div_ne_zero i a) ?_
  intro x
  rw [elapsed,RatioForces.logD,cosine]
  field_simp

end
end Three.SpaceTempo
