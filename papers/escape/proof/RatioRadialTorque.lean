import RatioRadialFrame

/-! Torque fixes the change of angular speed and forces the linear differential law. -/
namespace Three.RatioRadial
noncomputable section
open Polynomial RatioLocal RatioShape RatioScale
variable {E : Type*} [Field E] [CharZero E] {D F : E → E}
  {s x y a b c d u v w z k r α β γ p q h t : E} {A C W δ η a₀ c₀ δ₀ θ : E} {g : Clock D s}


omit [CharZero E] in
lemma Frame.rate (i : Frame F a b c d A C δ r w W z y)
    (n : δ≠0) (t : h*δ=C+F δ) (v : F w=w*θ) :
    (1-c^2)*(z+θ-h)= -c := by
  have j:=congrArg F i.mixed_momentum
  rw [two_mul,add_mul,i.law.add,prodD i.law (r*w),prodD i.law δ,i.step v,i.shape] at j
  apply mul_left_cancel₀ n
  linear_combination j - (z+θ)*i.mixed_momentum - i.torque - (1-c^2)*t

omit [CharZero E] in
lemma Frame.cost (i : Frame F a b c d A C δ r w W z y)
    (v : F w=w*θ) : F W*(1-c^2)=W*((1-c^2)*(3*z+2*θ)+2*c) := by
  have j:=congrArg F i.square
  rw [prodD i.law,prodD i.law,powerD i.law,powerD i.law,i.radius,i.shape,v] at j
  norm_num at j
  linear_combination j - (3*z+2*θ)*i.square

omit [CharZero E] in
lemma Frame.flow (i : Frame F a b c d A C δ r w W z y)
    (n : δ≠0) (t : h*δ=C+F δ) (v : F w=w*θ) : F W=A+h*W := by
  apply mul_right_cancel₀ i.gram
  linear_combination i.cost v + 2*W*i.rate n t v + (1-c^2)*i.factor n t

end
end Three.RatioRadial
