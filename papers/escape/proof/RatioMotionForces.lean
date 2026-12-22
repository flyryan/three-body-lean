import RatioMotionState

/-! Eliminate the accelerations from the length and momentum identities. -/
namespace Three.RatioMotion
noncomputable section
open Three RatioLocal RatioShape RatioScale RatioRadial
variable {E : Type} [Field E] [CharZero E] {D F : E → E}
  {a b c d e r l w z A C δ J W η s c₀ a₀ δ₀ : E} {X Y U P : V E}


variable (m : Motion D X Y U P a b e d r c)
include m

omit [CharZero E] in
lemma Motion.accU (Q : V E) :
    r^3*(Q ⋆₃ (D ∘ U))=a*(Q ⋆₃ X)+b*(Q ⋆₃ Y) := by
  rw [←dot_mul,m.left,dot_add,dot_mul,dot_mul]

omit [CharZero E] in
lemma Motion.accP (Q : V E) :
    r^3*(Q ⋆₃ (D ∘ P))=e*(Q ⋆₃ X)+d*(Q ⋆₃ Y) := by
  rw [←dot_mul,m.right,dot_add,dot_mul,dot_mul]

lemma Motion.first :
    r*(U ⋆₃ U)+(a+b*c)=r*((D r)^2+r*D (D r)) := by
  have j:=congrArg D m.xu
  rw [dot m.law,m.u,prodD m.law] at j
  have k:=m.accU X
  rw [m.xx,m.xy] at k
  apply mul_left_cancel₀ (pow_ne_zero 2 m.size)
  linear_combination r^3*j-k

lemma Motion.second :
    r*(P ⋆₃ P)+(d+e*c)=r*((D r)^2+r*D (D r)) := by
  have j:=congrArg D m.yp
  rw [dot m.law,m.v,prodD m.law] at j
  have k:=m.accP Y
  rw [m.yy,dot_comm Y X,m.xy] at k
  apply mul_left_cancel₀ (pow_ne_zero 2 m.size)
  linear_combination r^3*j-k

lemma Motion.delta :
    r*(U ⋆₃ U-P ⋆₃ P)= -(a-d+(b-e)*c) := by
  linear_combination m.first - m.second

lemma Motion.torque :
    2*r*D (impulse X Y U P)= -((b-e)*(1-c^2)+(a-d+(b-e)*c)*c) := by
  have j:=congrArg D (show impulse X Y U P+impulse X Y U P=X ⋆₃ P-Y ⋆₃ U by
    unfold impulse; ring)
  rw [m.law.add,m.law.sub,dot m.law,dot m.law,m.u,m.v,dot_comm P U] at j
  have k:=m.accP X
  have l:=m.accU Y
  rw [m.xx,m.xy] at k
  rw [m.yy,dot_comm Y X,m.xy] at l
  apply mul_left_cancel₀ (pow_ne_zero 2 m.size)
  linear_combination r^3*j+k-l

end
end Three.RatioMotion
