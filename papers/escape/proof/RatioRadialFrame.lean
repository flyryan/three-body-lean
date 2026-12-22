import RatioScaleFinal

/-! Scalar equations for the normalized planar motion. Here F c is one. -/
namespace Three.RatioRadial
noncomputable section
open Polynomial RatioLocal RatioShape RatioScale
variable {E : Type*} [Field E] [CharZero E] {D F : E → E}
  {s x y a b c d u v w z k r α β γ p q h t : E} {A C W δ η a₀ c₀ δ₀ θ : E} {g : Clock D s}


structure Frame (F : E→E) (a b c d A C δ r w W z y : E) : Prop where
  law : Law F
  moves : F c=1
  radius : F r=r*z
  split : δ=a-d+C*c
  combine : C=2*b-A
  gram : 1-c^2≠0
  speed : w≠0
  size : r≠0
  square : W*(1-c^2)=r^3*w^2
  mixed : 2*W*y=δ
  tangent : 2*A*y=δ*z+C+F δ
  torque : 2*r*w*F (r^2*w*y)= -(C*(1-c^2)+δ*c)
  acceleration : 4*r^2*w*F (r*w*z)=W*(1-2*y)^2+4*(a+b*c)

omit [CharZero E] in
lemma Frame.ne (i : Frame F a b c d A C δ r w W z y) : W≠0 := by
  have n:=mul_ne_zero (pow_ne_zero 3 i.size) (pow_ne_zero 2 i.speed)
  rw [←i.square] at n
  exact left_ne_zero_of_mul n

omit [CharZero E] in
lemma Frame.factor (i : Frame F a b c d A C δ r w W z y)
    (n : δ≠0) (t : h*δ=C+F δ) : W*(z+h)=A := by
  apply mul_left_cancel₀ n
  linear_combination -W*i.tangent + A*i.mixed + W*t

omit [CharZero E] in
lemma Frame.mixed_momentum (i : Frame F a b c d A C δ r w W z y) :
    2*(r*w)*(r^2*w*y)=δ*(1-c^2) := by
  linear_combination -2*y*i.square + (1-c^2)*i.mixed

omit [CharZero E] in
lemma Frame.shape (i : Frame F a b c d A C δ r w W z y) :
    F (1-c^2)= -2*c := by
  rw [i.law.sub,i.law.one,pow_two,prodD i.law,i.moves]
  ring

omit [CharZero E] in
lemma Frame.step (i : Frame F a b c d A C δ r w W z y)
    (v : F w=w*θ) : F (r*w)=r*w*(z+θ) := by
  rw [prodD i.law,i.radius,v]
  ring

end
end Three.RatioRadial
