import ShapeMatrixCore

/-! The normalized arm cosine is fixed in the weighted equations. -/
namespace Three.ShapeMatrix
noncomputable section
open Three RatioLocal SpaceRows SpaceForm SpaceGravity RatioMotion RatioForces SpaceSpeeds ShapeRoot ShapeMatch SpaceTempo ShapeForce ShapeRadical RatioNewton 
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {X Y V₁ V₂ : V E}
  {g₀ : Clock H s} {n o a₀ b₀ c₀ d₀ A₀ C₀ ι : E}
  {W₁ W₂ : V E}


theorem constant (o : Fixed D k u v b h L)
    (m : Motion D X Y V₁ V₂ (leftX k u v b h s z) (leftY v h L s z)
      (rightX k u v b h L s z) (rightY u v k b h s z) r c)
    (nonzero : L≠0) (gap : L^2-1≠0)
    (ok : lead (lowerMass h b u v) (upperMass h v) L≠0)
    (sum : lowerMass h b u v+upperMass h v≠0)
    (t : s^2+2*L*c=1+L^2) (n : s≠0) (nz : z≠0)
    (hp : D p=0) (hq : D q=0) (p₀ : p≠0) (hz : z^2=p+q*s^2) : D c=0 := by
  have y:=o.parameters m.law nonzero gap ok
  refine ShapeForce.constant y m sum t n ?_
  intro i
  have g:=y.axis m.law t i n
  refine (o.transport c s).force g (ShapeRadical.small g ?_ ?_ hz nz p₀) <;>
    simp only [logD,cosine,hp,hq,mul_zero]

end
end Three.ShapeMatrix
