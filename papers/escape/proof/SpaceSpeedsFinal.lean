import SpaceSpeedsMixed

/-! A second torque relation when the shape is constant. -/
namespace Three.SpaceSpeeds
noncomputable section
open Three RatioMotion RatioForces RatioLocal 
variable {E : Type} [Field E] [CharZero E] {D F : E → E}
  {a b c d e r l w z A C δ J W η s c₀ a₀ δ₀ : E} {X Y U P : V E} {k u v L M : E}


variable (m : RatioMotion.Motion D X Y U P a b e d r c)
include m

lemma mixed_torque (g : D c=0) (b₀ : D b=0) (e₀ : D e=0) :
    2*(a-d+(b-e)*c)*impulse X Y U P= -(b+e)*(1-c^2)*r*D r := by
  have i:=mix_constant m g
  have j:=congrArg D i
  have h : D 2=0:=by rw [show (2:E)=1+1 by norm_num,m.law.add,m.law.one,add_zero]
  simp only [m.law.neg,m.law.sub,prodD m.law,m.law.add,m.law.one,
    pow_two,g,b₀,e₀,h] at j
  have x:=mean m
  have y:=product m
  rw [g] at x y
  linear_combination r^2*j-r*D r*i-2*y+2*c*x

lemma pair (g : D c=0) (a₀ : D a=0) (b₀ : D b=0) (e₀ : D e=0) (d₀ : D d=0) :
    2*(b+e)*impulse X Y U P=(a-d+(b-e)*c)*r*D r ∧
    2*(a-d+(b-e)*c)*impulse X Y U P= -(b+e)*(1-c^2)*r*D r := by
  refine ⟨?_,mixed_torque m g b₀ e₀⟩
  have j:=m.tangent
  simp only [prodD m.law,m.law.add,m.law.sub,g,a₀,d₀,b₀,e₀] at j
  linear_combination j

end
end Three.SpaceSpeeds
