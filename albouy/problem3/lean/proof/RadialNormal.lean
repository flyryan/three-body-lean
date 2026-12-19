import RadialRelease

/-! The two independent changes of momentum normal to the
configuration plane preserve all three radial rates. They change
two angular readouts while keeping the normal one fixed. -/
namespace Three.RealPhase.Data.Radial
noncomputable section
open Three.Radial Symmetry MvPolynomial

variable {a b : V Phase} (m : Data) (e : Edge) (ℓ : V ℝ)
def Perp (z : V Phase) := Xcol ⋆₃ z=0 ∧ Ycol ⋆₃ z=0

lemma perpendicular : Perp normalXY := by
  constructor
  · rw [normalXY,dot_comm,cross_dot_l]
  rw [normalXY,dot_comm,cross_dot_r]

lemma ortho (p : Perp a) (q : Perp b) : m.impulse a b (rate e)=0 := by
  rw [rate,dif_dot (m.impulse_law a b),m.fixed_col,zero_dot,zero_add]
  have x : edgeP .x ⋆₃ a=0 := p.1
  have y : edgeP .y ⋆₃ a=0 := p.2
  have u : edgeP .x ⋆₃ b=0 := q.1
  have v : edgeP .y ⋆₃ b=0 := q.2
  cases e with
  | x => rw [m.impulse_ve1,dot_sub,dot_mul,dot_mul,x,u];ring
  | y => rw [m.impulse_ve2,dot_sub,dot_mul,dot_mul,y,v];ring
  | z =>
    rw [zcol,Xcol,Ycol,zvel,dif_add (m.impulse_law _ _),m.impulse_ve1,m.impulse_ve2]
    simp only [add_dot,dot_add,dot_sub,dot_mul,x,y,u,v,mul_zero,sub_zero,zero_add]

lemma dX : m.impulse 0 normalXY (m.errL ℓ ⋆₃ Xcol)=normalXY ⋆₃ normalXY := by
  rw [m.dot_x_imp,cycle_dot,cycle_dot];rfl

lemma dY : m.impulse normalXY 0 (m.errL ℓ ⋆₃ Ycol)= -(normalXY ⋆₃ normalXY) := by
  rw [m.dot_y_imp,cycle_dot,cycle_dot,cross_flip Ycol Xcol]
  change (-normalXY) ⋆₃ normalXY=_
  simp [dot3];ring

lemma dN (a b) : m.impulse a b (m.errL ℓ ⋆₃ normalXY)=
    (Xcol ×₃ a) ⋆₃ normalXY+(Ycol ×₃ b) ⋆₃ normalXY := by
  rw [dif_dot (m.impulse_law _ _),m.jShift,m.fixed_normal,dot_zero,add_zero,add_dot]

lemma dFirst : m.impulse 0 normalXY (m.errL ℓ ⋆₃ normalXY)=0 := by
  rw [dN,cross_zero,zero_dot,cross_dot_r,zero_add]
lemma dSecond : m.impulse normalXY 0 (m.errL ℓ ⋆₃ normalXY)=0 := by
  rw [dN,cross_zero,zero_dot,cross_dot_r,zero_add]
lemma dThird (u v) :
    kick m u v Ycol (m.errL ℓ ⋆₃ normalXY)=sc u*(normalXY ⋆₃ normalXY) := by
  rw [kick,dN,cross_scaled,cross_scaled,cross_self,smul_zero,zero_dot,add_zero,mul_dot]
  rfl

end
end Three.RealPhase.Data.Radial
