import RatioRadialTorque

/-! Recovering the radial term under the change to the cosine derivative. -/
namespace Three.RatioRadial
noncomputable section
open Polynomial RatioLocal RatioShape RatioScale
variable {E : Type*} [Field E] [CharZero E] {D F : E → E}
  {s x y a b c d u v w z k r α β γ p q h t : E} {A C W δ η a₀ c₀ δ₀ θ : E} {g : Clock D s}


omit [CharZero E] in
lemma Frame.direction (i : Frame F a b c d A C δ r w W z y)
    (n : δ≠0) (t : h*δ=C+F δ) (v : F w=w*θ) :
    W^2*(F z+h*z)=W*F A-A^2-W^2*(F h+h^2) := by
  have j:=congrArg F (i.factor n t)
  rw [prodD i.law,i.law.add,i.flow n t v] at j
  linear_combination W*j - A*i.factor n t

omit [CharZero E] in
lemma Frame.radius_term (i : Frame F a b c d A C δ r w W z y)
    (n : δ≠0) (t : h*δ=C+F δ) (v : F w=w*θ) :
    r^2*w*F (r*w*z)=W*((1-c^2)*(F z+h*z)-c*z) := by
  rw [prodD i.law,i.step v]
  linear_combination -(F z+(z+θ)*z)*i.square + W*z*i.rate n t v

omit [CharZero E] in
lemma Frame.forcing (i : Frame F a b c d A C δ r w W z y)
    (n : δ≠0) (t : h*δ=C+F δ) (v : F w=w*θ) :
    4*W^2*((1-c^2)*(F z+h*z)-c*z)=(W-δ)^2+4*(a+b*c)*W := by
  rw [show 4*W^2=4*W*W by ring,mul_assoc (4*W),←i.radius_term n t v]
  linear_combination W*i.acceleration - (2*W*(1-y)-δ)*i.mixed

end
end Three.RatioRadial
