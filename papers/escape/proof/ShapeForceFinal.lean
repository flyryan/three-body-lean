import ShapeForceRead

/-! A nonzero inverse-cube contribution with this coefficient matrix rules out a changing arm angle. -/
namespace Three.ShapeForce
noncomputable section
open Three RatioLocal SpaceRows SpaceForm SpaceGravity RatioMotion RatioForces SpaceSpeeds ShapeRoot ShapeMatch SpaceTempo 
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {X Y V₁ V₂ : V E}
  {g₀ : Clock H s} {n o a₀ b₀ c₀ d₀ A₀ C₀ ι : E}


theorem constant (p₀ : Parameters D k u v L) (m : Motion D X Y V₁ V₂ a b e d r c)
    (n : u+v≠0) (t : s^2+2*L*c=1+L^2) (z : s≠0)
    (h : ∀ i : D c≠0, Core (p₀.axis m.law t i z) u v L a b e d) :
    D c=0 := by
  by_contra i
  have frame:=SpaceTempo.physical p₀ m n t z i
  have g:=p₀.axis m.law t i z
  have y:=Core.limit (p₀.transfer s c) g n t (p₀.change g).step (h i)
  exact ShapeMatch.inconsistent y (SpaceFlux.laws frame m (SpaceFlux.lifted
    m.size z frame.changing n _ _ _ _))

end
end Three.ShapeForce
