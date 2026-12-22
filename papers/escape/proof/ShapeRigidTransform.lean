import ShapeRigidRates

/-! Rigidity for a nonsingular weighted relation. -/
namespace Three.ShapeRigid
noncomputable section
open Three RatioLocal SpaceRows SpaceForm SpaceGravity RatioMotion RatioForces SpaceSpeeds ShapeRoot ShapeMatch SpaceTempo ShapeForce ShapeRadical RatioNewton ShapeMatrix ShapeEdges
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {X Y V₁ V₂ : V E}
  {g₀ : Clock H s} {n o a₀ b₀ c₀ d₀ A₀ C₀ ι : E}
  {W₁ W₂ : V E}


theorem pair (m₀ : Edges D k u v r l w X Y V₁ V₂)
    (o : Fixed D k u v b h L) (df : D f=0) (hb : h=1+b)
    (q : l^2+b*w^2=f*r^2) (hl : L^2=h*f-b)
    (h₀ : h≠0) (L₀ : L≠0) (l₀ : l≠0) (f₀ : f≠0)
    (gap : L^2-1≠0)
    (ok : lead (lowerMass h b u v) (upperMass h v) L≠0)
    (tot : lowerMass h b u v+upperMass h v≠0) : D (l/r)=0 ∧ D (w/r)=0 := by
  have y:=system m₀ o h₀ L₀ l₀ hb hl q
  have a:=cosine_eq m₀ L₀ hb hl q
  have n:=div_ne_zero (mul_ne_zero h₀ m₀.wz) m₀.rx
  have nz:=div_ne_zero l₀ m₀.rx
  have z:=side m₀ h₀ q
  have c₀ : D (-(b/h^2))=0 := by
    have k:=Umbilic.killDiv m₀.law o.cb (b:=h^2) (by rw [pow_two,prodD m₀.law,o.ch];ring)
    rw [m₀.law.neg,k,neg_zero]
  have i:=ShapeMatrix.constant o y L₀ gap ok tot a n nz df c₀ f₀ z
  have j:=vanishing m₀.law i o.cL a n
  exact ⟨second m₀.law df c₀ z nz j, scaled m₀.law o.ch h₀ j⟩

end
end Three.ShapeRigid
