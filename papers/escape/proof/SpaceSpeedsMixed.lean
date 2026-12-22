import SpaceSpeedsRates

/-! The second derivative of the angle, including both normal speeds. -/
namespace Three.SpaceSpeeds
noncomputable section
open Three RatioMotion RatioForces RatioLocal 
variable {E : Type} [Field E] [CharZero E] {D F : E → E}
  {a b c d e r l w z A C δ J W η s c₀ a₀ δ₀ : E} {X Y U P : V E} {k u v L M : E}


variable (m : RatioMotion.Motion D X Y U P a b e d r c)
include m

lemma cross_rate :
    r*(2*(U ⋆₃ P)-2*c*average U P)+(b+e)*(1-c^2)=
      4*r^2*D r*D c+r^3*D (D c) := by
  have h:=congrArg D m.mix
  have i:=m.accP X
  have j:=m.accU Y
  rw [m.xx,m.xy] at i
  rw [dot_comm Y X,m.xy,m.yy] at j
  rw [m.law.add,m.law.add,RatioMotion.dot m.law,RatioMotion.dot m.law,
      m.u,m.v,dot_comm P U] at h
  simp only [pow_two,prodD m.law,show D 2=0 by
    rw [show (2:E)=1+1 by norm_num,m.law.add,m.law.one,add_zero]] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 m.size)
  unfold average
  linear_combination r^3*h-i-j-c*r^2*m.first-c*r^2*m.second

lemma mix_constant (g : D c=0) :
    2*r*(U ⋆₃ P-c*average U P)= -((b+e)*(1-c^2)) := by
  have k:=cross_rate m
  rw [g,m.law.zero] at k
  linear_combination k

end
end Three.SpaceSpeeds
