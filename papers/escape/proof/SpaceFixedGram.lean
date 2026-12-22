import SpaceFixedPair

/-! When all four projections vanish the velocity Gram determinant has two incompatible values. -/
namespace Three.SpaceFixed
noncomputable section
open Three RatioMotion RatioForces RatioLocal SpaceSpeeds
variable {E : Type} [Field E] [CharZero E] {D F : E → E}
  {a b c d e r l w z A C δ J W η s c₀ a₀ δ₀ : E} {X Y U P : V E} {k u v L M : E}


variable (m : RatioMotion.Motion D X Y U P a b e d r c)
include m
omit [CharZero E]

lemma singular (n : 1-c^2≠0)
    (g : X ⋆₃ U=0 ∧ Y ⋆₃ P=0 ∧ X ⋆₃ P=0 ∧ Y ⋆₃ U=0) :
    U ⋆₃ U*(P ⋆₃ P)=U ⋆₃ P*(P ⋆₃ U) := by
  obtain ⟨i,u⟩:=measured m g.1 g.2.2.2 n
  obtain ⟨j,p⟩:=measured m g.2.2.1 g.2.1 n
  rw [u,p]
  simp only [mul_dot,dot_mul]
  ring

lemma rows (g : X ⋆₃ U=0 ∧ Y ⋆₃ P=0 ∧ X ⋆₃ P=0 ∧ Y ⋆₃ U=0) :
    r*(U ⋆₃ U)= -(a+b*c) ∧ r*(P ⋆₃ P)= -(d+e*c) ∧
    r*(U ⋆₃ P)= -(e+d*c) ∧ r*(P ⋆₃ U)= -(b+a*c) := by
  obtain ⟨i,j,h,k⟩:=g
  replace i:=congrArg D i
  replace j:=congrArg D j
  replace h:=congrArg D h
  replace k:=congrArg D k
  rw [RatioMotion.dot m.law,m.u,m.law.zero] at i h
  rw [RatioMotion.dot m.law,m.v,m.law.zero] at j k
  have u:=m.accU X
  have v:=m.accP Y
  have w:=m.accP X
  have z:=m.accU Y
  rw [m.xx,m.xy] at u w
  rw [m.yy,dot_comm Y X,m.xy] at v z
  refine ⟨?_,?_,?_,?_⟩ <;> apply mul_left_cancel₀ (pow_ne_zero 2 m.size)
  · linear_combination r^3*i-u
  · linear_combination r^3*j-v
  · linear_combination r^3*h-w
  · linear_combination r^3*k-z

lemma force_rank (n : 1-c^2≠0)
    (g : X ⋆₃ U=0 ∧ Y ⋆₃ P=0 ∧ X ⋆₃ P=0 ∧ Y ⋆₃ U=0) : a*d-b*e=0 := by
  have i : (r*(U ⋆₃ U))*(r*(P ⋆₃ P))=(r*(U ⋆₃ P))*(r*(P ⋆₃ U)) := by
    linear_combination r^2*singular m n g
  obtain ⟨u,v,w,z⟩:=rows m g
  rw [u,v,w,z] at i
  apply mul_right_cancel₀ n
  linear_combination i

end
end Three.SpaceFixed
