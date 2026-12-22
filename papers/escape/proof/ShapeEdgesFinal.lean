import ShapeEdgesGeometry

/-! Newtonian accelerations and the weighted arm equation. -/
namespace Three.ShapeEdges
noncomputable section
open Three RatioLocal SpaceRows SpaceForm SpaceGravity RatioMotion RatioForces SpaceSpeeds ShapeRoot ShapeMatch SpaceTempo ShapeForce ShapeRadical RatioNewton ShapeMatrix
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {X Y V₁ V₂ : V E}
  {g₀ : Clock H s} {n o a₀ b₀ c₀ d₀ A₀ C₀ ι : E}
  {W₁ W₂ : V E}


variable (m₀ : Edges D k u v r l w X Y V₁ V₂)
include m₀

omit [CharZero E] in
lemma system (o : Fixed D k u v b h L) (h₀ : h≠0) (L₀ : L≠0) (l₀ : l≠0)
    (hb : h=1+b) (l₁ : L^2=h*f-b) (q : l^2+b*w^2=f*r^2) :
    Motion D X (arm b h L X Y) V₁ (arm b h L V₁ V₂)
      (leftX k u v b h (h*w/r) (l/r)) (leftY v h L (h*w/r) (l/r))
      (rightX k u v b h L (h*w/r) (l/r)) (rightY u v k b h (h*w/r) (l/r))
      r (theta b h L r X Y) := by
  refine ⟨m₀.law,m₀.rx,m₀.dx,?_,?_,?_,m₀.xx,full m₀ L₀ hb l₁ q,mixed m₀⟩
  · rw [rate m₀.law o.cL o.cb o.ch,m₀.dx,m₀.dy]
  · rw [m₀.du,left m₀.rx l₀ m₀.wz L₀ h₀ hb]
  rw [rate m₀.law o.cL o.cb o.ch,m₀.du,m₀.dp,right m₀.rx l₀ m₀.wz L₀ h₀ hb]

omit [CharZero E] in
lemma side (h₀ : h≠0) (q : l^2+b*w^2=f*r^2) :
    (l/r)^2=f+(-(b/h^2))*(h*w/r)^2 := by
  have :=m₀.rx
  field_simp
  linear_combination q

end
end Three.ShapeEdges
