import ShapeEdgesFinal

/-! The cosine and both normalized lengths have the same constant shape. -/
namespace Three.ShapeRigid
noncomputable section
open Three RatioLocal SpaceRows SpaceForm SpaceGravity RatioMotion RatioForces SpaceSpeeds ShapeRoot ShapeMatch SpaceTempo ShapeForce ShapeRadical RatioNewton ShapeMatrix ShapeEdges
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {X Y V₁ V₂ : V E}
  {g₀ : Clock H s} {n o a₀ b₀ c₀ d₀ A₀ C₀ ι : E}
  {W₁ W₂ : V E}


lemma vanishing (m : Law D) (p : D c=0) (n : D L=0) (q : s^2+2*L*c=1+L^2)
    (nz : s≠0) : D s=0 := by
  have a:=congrArg D q
  rw [two_mul,add_mul,m.add,powerD m s 1,m.add,prodD m,m.add,powerD m L 1,n,p,m.one] at a
  norm_num at a
  exact a.resolve_left nz

lemma second (m : Law D) (p : D f=0) (n : D a=0) (q : z^2=f+a*s^2)
    (nz : z≠0) (r₀ : D s=0) : D z=0 := by
  have j:=congrArg D q
  rw [powerD m z 1,m.add,prodD m,powerD m s 1,n,p,r₀] at j
  norm_num at j
  exact j.resolve_left nz

omit [CharZero E] in
lemma scaled (m : Law D) (n : D h=0) (nz : h≠0) (p : D (h*w/r)=0) : D (w/r)=0 := by
  rw [mul_div_assoc,prodD m,n,zero_mul,zero_add] at p
  exact (mul_eq_zero.mp p).resolve_left nz

end
end Three.ShapeRigid
