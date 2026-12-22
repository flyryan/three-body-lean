import RatioMotionForces

/-! The plane condition enters only in two Gram identities. -/
namespace Three.RatioMotion
noncomputable section
open Three RatioLocal RatioShape RatioScale RatioRadial
variable {E : Type} [Field E] [CharZero E] {D F : E → E}
  {a b c d e r l w z A C δ J W η s c₀ a₀ δ₀ : E} {X Y U P : V E}


variable (m : Motion D X Y U P a b e d r c)
include m

lemma Motion.tangent :
    2*(b+e)*impulse X Y U P=(a-d+(b-e)*c)*r*D r+
      r^2*((b-e)*D c+D (a-d+(b-e)*c)) := by
  have j:=congrArg D m.delta
  rw [prodD m.law,m.law.sub,dot m.law,dot m.law,m.law.neg,
    dot_comm (D ∘ U) U,dot_comm (D ∘ P) P] at j
  have k:=m.accU U
  have l:=m.accP P
  rw [dot_comm U X,dot_comm U Y,m.xu,m.yu] at k
  rw [dot_comm P X,dot_comm P Y,m.yp,m.xp] at l
  linear_combination -r^2*j+r*D r*m.delta+2*k-2*l

lemma Motion.planar_left (f : (X ×₃ Y) ⋆₃ U=0) :
    4*r^2*(1-c^2)*(U ⋆₃ U-(D r)^2)=(r^2*D c-2*impulse X Y U P)^2 := by
  have k:=Umbilic.Pole.gram X Y U
  rw [f,cross_sq,dot_comm Y X,m.xx,m.yy,m.xy,m.xu,m.yu] at k
  apply mul_left_cancel₀ (pow_ne_zero 2 m.size)
  linear_combination -4*k

lemma Motion.planar_right (f : (X ×₃ Y) ⋆₃ P=0) :
    4*r^2*(1-c^2)*(P ⋆₃ P-(D r)^2)=(r^2*D c+2*impulse X Y U P)^2 := by
  have k:=Umbilic.Pole.gram X Y P
  rw [f,cross_sq,dot_comm Y X,m.xx,m.yy,m.xy,m.yp,m.xp] at k
  apply mul_left_cancel₀ (pow_ne_zero 2 m.size)
  linear_combination -4*k

lemma Motion.transport (f : (X ×₃ Y) ⋆₃ U=0) (j : (X ×₃ Y) ⋆₃ P=0) :
    2*r*D c*impulse X Y U P=(a-d+(b-e)*c)*(1-c^2) := by
  apply mul_left_cancel₀ m.size
  linear_combination m.planar_left f/4-m.planar_right j/4-r*(1-c^2)*m.delta

end
end Three.RatioMotion
