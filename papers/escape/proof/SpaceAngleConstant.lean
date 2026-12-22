import SpaceFluxFinal

/-! The normalized kinetic rows contradict a moving cosine of the two original arms. -/
namespace Three.SpaceAngle
noncomputable section
open Three RatioLocal SpaceRows SpaceForm SpaceGravity RatioMotion RatioForces SpaceSpeeds SpaceTempo
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {X Y V₁ V₂ : V E}


theorem constant (p₀ : Parameters D k u v L) (m : Motion D X Y V₁ V₂
    (aa k u v s) (bb v L s) (ee u L s) (dd k u v L s) r c)
    (n : u+v≠0) (t : s^2+2*L*c=1+L^2) (z : s≠0) : D c=0 := by
  by_contra i
  have frame:=SpaceTempo.physical p₀ m n t z i
  have g:=p₀.axis m.law t i z
  have y:=SpaceGravity.limit (p₀.transfer s c) g n t (p₀.change g).step
  exact SpaceChart.inconsistent y (SpaceFlux.laws frame m (SpaceFlux.lifted
    m.size z frame.changing n _ _ _ _))

end
end Three.SpaceAngle
