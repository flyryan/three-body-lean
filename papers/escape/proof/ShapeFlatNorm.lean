import ShapeRigidFinal

/-! A singular weight relation can place the vertex only on the segment. -/
namespace Three.ShapeFlat
noncomputable section
open Three RatioLocal SpaceRows SpaceForm SpaceGravity RatioMotion RatioForces SpaceSpeeds ShapeRoot ShapeMatch SpaceTempo ShapeForce ShapeRadical RatioNewton ShapeMatrix ShapeEdges ShapeRigid
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {X Y V₁ V₂ : V E}
  {g₀ : Clock H s} {n o a₀ b₀ c₀ d₀ A₀ C₀ ι : E}
  {W₁ W₂ : V E}
  [LinearOrder E] [IsStrictOrderedRing E]


omit [CharZero E] in
lemma vanish (m : Edges D k u v r l w X Y V₁ V₂)
    (q : l^2+b*w^2=f*r^2) (s₀ : (1+b)*f-b≤0) :
    (1+b) • Y = b • X := by
  by_contra n
  have i:=Umbilic.pos (sub_ne_zero.mpr n)
  rw [ShapeEdges.lengths m rfl,q,show (1+b)*(f*r^2)-b*r^2=((1+b)*f-b)*r^2 by ring] at i
  exact i.not_ge (mul_nonpos_of_nonpos_of_nonneg s₀ (sq_nonneg r))

omit [CharZero E] in
lemma rigid (m : Edges D k u v r l w X Y V₁ V₂) (br : 0<b)
    (r₀ : 0<r) (l₀ : 0<l) (w₀ : 0<w)
    (q : l^2+b*w^2=f*r^2) (s₀ : (1+b)*f-b≤0) :
    l/r=b/(1+b) ∧ w/r=1/(1+b) := by
  have a:=vanish m q s₀
  have i:=congrArg (fun x:V E=>x ⋆₃ x) a
  rw [mul_dot,dot_mul,mul_dot,dot_mul,m.xx,m.yy] at i
  have j : (1+b) • (Y-X) = -X := by
    rw [smul_sub,a,add_smul,one_smul]
    abel
  have v:=congrArg (fun x:V E=>x ⋆₃ x) j
  rw [mul_dot,dot_mul,m.zz,show (-X) ⋆₃ (-X) = X ⋆₃ X by simp [dot3],m.xx] at v
  have n : 0<1+b:=by positivity
  constructor
  · rw [div_eq_div_iff r₀.ne' n.ne']
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    linear_combination i
  rw [div_eq_div_iff r₀.ne' n.ne']
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  linear_combination v

end
end Three.ShapeFlat
