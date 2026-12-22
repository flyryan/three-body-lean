import SpaceSpeedsFinal

/-! Constant shape with nondegenerate force difference allows no scale change or in-plane motion. -/
namespace Three.SpaceFixed
noncomputable section
open Three RatioMotion RatioForces RatioLocal SpaceSpeeds
variable {E : Type} [Field E] [CharZero E] {D F : E → E}
  {a b c d e r l w z A C δ J W η s c₀ a₀ δ₀ : E} {X Y U P : V E} {k u v L M : E}


lemma stop {B : E} (n : r≠0) (t : δ^2+A^2*B≠0)
    (i : 2*A*J=δ*r*w) (j : 2*δ*J= -A*B*r*w) : w=0 ∧ J=0 := by
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero t n)
    rw [mul_zero]
    linear_combination A*j-δ*i
  · apply mul_left_cancel₀ t
    rw [mul_zero]
    linear_combination A*B*i/2+δ*j/2

variable (m : RatioMotion.Motion D X Y U P a b e d r c)
include m

lemma perpendicular (g : D c=0) (s : D r=0) (i : impulse X Y U P=0) :
    X ⋆₃ U=0 ∧ Y ⋆₃ P=0 ∧ X ⋆₃ P=0 ∧ Y ⋆₃ U=0 := by
  rw [m.xu,m.yp,m.xp,m.yu,s,i,g]
  simp

omit [CharZero E] in
lemma measured {Z : V E} (o : X ⋆₃ Z=0) (p : Y ⋆₃ Z=0) (n : 1-c^2≠0) :
    ∃ d : E, Z=d • (X ×₃ Y) := by
  apply Symmetry.Gram.Coordinates.proportional
  · rw [cross_flip,double_cross,dot_comm Z,dot_comm Z,p,o,zero_smul,zero_smul,sub_zero,neg_zero]
  rw [cross_sq,m.xx,m.yy,m.xy,show r^2*r^2-(r^2*c)^2=r^4*(1-c^2) by ring]
  exact mul_ne_zero (pow_ne_zero _ m.size) n

end
end Three.SpaceFixed
