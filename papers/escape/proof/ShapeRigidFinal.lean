import ShapeRigidTransform

/-! For positive masses the parameter checks follow from the geometry. -/
namespace Three.ShapeRigid
noncomputable section
open Three RatioLocal SpaceRows SpaceForm SpaceGravity RatioMotion RatioForces SpaceSpeeds ShapeRoot ShapeMatch SpaceTempo ShapeForce ShapeRadical RatioNewton ShapeMatrix ShapeEdges
variable {E : Type} [Field E] [CharZero E] {D H F : E → E}
  {a b c d e f g h i j k l m p q r s t u v w x y z : E}
  {A B C J M N S T U W K L R Z Y α β γ δ θ η σ ρ : E} {X Y V₁ V₂ : V E}
  {g₀ : Clock H s} {n o a₀ b₀ c₀ d₀ A₀ C₀ ι : E}
  {W₁ W₂ : V E}


theorem ratios [LinearOrder E] [IsStrictOrderedRing E]
    (m₀ : Edges D k u v r l w X Y V₁ V₂)
    (hu : 0<u) (hv : 0<v) (hb : 0<b) (hf : 0<f) (hl : 0<L) (l₀ : l≠0)
    (db : D b=0) (df : D f=0) (dl : D L=0)
    (q : l^2+b*w^2=f*r^2) (z : L^2=(1+b)*f-b) (n : f≠1) :
    D (l/r)=0 ∧ D (w/r)=0 := by
  have ho : Fixed D k u v b (1+b) L :=
    ⟨m₀.constant.1,m₀.constant.2.1,m₀.constant.2.2,db,
      by rw [m₀.law.add,m₀.law.one,db,zero_add],dl⟩
  have ph : 0<1+b:=by positivity
  have pu : 0<lowerMass (1+b) b u v:=by unfold lowerMass;positivity
  have pv : 0<upperMass (1+b) v:=by unfold upperMass;positivity
  have e : L^2-1≠0 := by
    rw [show L^2-1=(1+b)*(f-1) by rw [z];ring]
    exact mul_ne_zero ph.ne' (sub_ne_zero.mpr n)
  exact pair m₀ ho df rfl q z ph.ne' hl.ne' l₀ hf.ne' e
    (add_pos (mul_pos pv hl) (div_pos pu hl)).ne' (add_pos pu pv).ne'

end
end Three.ShapeRigid
