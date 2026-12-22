import RatioRigidMetric

/-! A constant planar shape forces the two off-diagonal coefficients to sum to zero. -/
namespace Three.RatioRigid
noncomputable section
open Three RatioMotion RatioForces
variable {E : Type} [Field E] [CharZero E] {D F : E → E}
  {a b c d e r l w z A C δ J W η s c₀ a₀ δ₀ : E} {X Y U P : V E} {k u v L : E}


variable (m : RatioMotion.Motion D X Y U P a b e d r c) (f : (X ×₃ Y) ⋆₃ U=0)
  (j : (X ×₃ Y) ⋆₃ P=0) (n : 1-c^2≠0) (t : D c=0)
include m f j n t

lemma sum : b+e=0 := by
  have u : X ⋆₃ P+Y ⋆₃ U=(c+c)*(r*D r) := by
    rw [m.mix,t];ring
  have i:=congrArg D u
  rw [m.law.add,RatioMotion.dot m.law,RatioMotion.dot m.law,prodD m.law,
      m.law.add,prodD m.law,t,m.u,m.v,dot_comm P U,same m f j n t] at i
  have x:=m.accP X
  have y:=m.accU Y
  rw [m.xx,m.xy] at x
  rw [m.yy,dot_comm Y X,m.xy] at y
  apply mul_right_cancel₀ n
  apply mul_left_cancel₀ (pow_ne_zero 2 m.size)
  linear_combination r^3*i-x-y-2*c*r^2*m.first+c*r^2*split m f j n t

end
end Three.RatioRigid
