import ShapeEdgesArm

/-! The weighted quadratic identity equalizes the arm lengths. -/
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
lemma mixed : X ⋆₃ arm b h L X Y = r^2*theta b h L r X Y := by
  rw [theta,mul_div_cancel₀ _ (pow_ne_zero 2 m₀.rx)]

omit [CharZero E] in
lemma lengths (hb : h=1+b) :
    (h • Y-b • X) ⋆₃ (h • Y-b • X) = h*(l^2+b*w^2)-b*r^2 := by
  have j:=m₀.zz
  rw [sub_dot,dot_sub,dot_sub,dot_comm Y X,m₀.xx,m₀.yy] at j
  simp only [sub_dot,dot_sub,mul_dot,dot_mul,dot_comm Y X,m₀.xx,m₀.yy]
  rw [hb]
  linear_combination b*(1+b)*j

omit [CharZero E] in
lemma full (L₀ : L≠0) (hb : h=1+b) (l₁ : L^2=h*f-b)
    (q : l^2+b*w^2=f*r^2) : arm b h L X Y ⋆₃ arm b h L X Y = r^2 := by
  rw [arm,mul_dot,dot_mul,lengths m₀ hb,q]
  field_simp
  rw [l₁]
  ring

omit [CharZero E] in
lemma cosine_eq (L₀ : L≠0) (hb : h=1+b) (l₁ : L^2=h*f-b)
    (q : l^2+b*w^2=f*r^2) : (h*w/r)^2+2*L*theta b h L r X Y=1+L^2 := by
  have j:=m₀.zz
  rw [sub_dot,dot_sub,dot_sub,dot_comm Y X,m₀.xx,m₀.yy] at j
  rw [theta,arm,dot_mul,dot_sub,dot_mul,dot_mul,m₀.xx]
  have :=m₀.rx
  field_simp
  rw [l₁,hb]
  linear_combination (1+b)*(q-j)

end
end Three.ShapeEdges
