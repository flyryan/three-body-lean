import RatioForcesFinal

/-! When the angle is fixed, the velocity triangle has the same cosine. -/
namespace Three.RatioRigid
noncomputable section
open Three RatioMotion RatioForces
variable {E : Type} [Field E] [CharZero E] {D F : E → E}
  {a b c d e r l w z A C δ J W η s c₀ a₀ δ₀ : E} {X Y U P : V E} {k u v L : E}


variable (m : RatioMotion.Motion D X Y U P a b e d r c) (f : (X ×₃ Y) ⋆₃ U=0)
  (j : (X ×₃ Y) ⋆₃ P=0) (n : 1-c^2≠0) (t : D c=0)
include m f j n t

lemma split : a-d+(b-e)*c=0 := by
  have h:=m.transport f j
  rw [t,mul_zero,zero_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_right n

lemma equal : U ⋆₃ U=P ⋆₃ P := by
  have h:=m.delta
  rw [split m f j n t,neg_zero] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left m.size)

lemma same : U ⋆₃ P=c*(U ⋆₃ U) := by
  have k:=Umbilic.Pole.gram X Y (U+P)
  rw [dot_add,f,j,cross_sq,dot_comm Y X,m.xx,m.yy,m.xy,dot_add X,dot_add Y,
      dot_add (U+P),add_dot,add_dot,dot_comm P U,m.xu,m.yu,m.xp,m.yp,t,
      ←equal m f j n t] at k
  have h:=m.planar_left f
  rw [t] at h
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2:E)≠0)
    (pow_ne_zero 4 m.size)) n)
  linear_combination -k-((1+c)*r^2/2)*h

end
end Three.RatioRigid
