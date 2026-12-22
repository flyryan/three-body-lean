import RatioMotionPlanar

/-! From physical time to differentiation with respect to the cosine. -/
namespace Three.RatioMotion
noncomputable section
open Three RatioLocal RatioShape RatioScale RatioRadial
variable {E : Type} [Field E] [CharZero E] {D F : E → E}
  {a b c d e r l w z A C δ J W η s c₀ a₀ δ₀ : E} {X Y U P : V E} {y : E} {g : Clock F s}


def cosine (D : E→E) (c : E) (x : E) := (D c)⁻¹*D x

omit [CharZero E] in
lemma clock (n : D c≠0) (x : E) : D c*cosine D c x=D x := by
  rw [cosine,←mul_assoc,mul_inv_cancel₀ n,one_mul]

lemma Motion.frame (m : Motion D X Y U P a b e d r c)
    (f : (X ×₃ Y) ⋆₃ U=0) (j : (X ×₃ Y) ⋆₃ P=0)
    (n : D c≠0) (l : 1-c^2≠0) (hz : r*D c*z=D r)
    (hy : r^2*D c*y=impulse X Y U P) (hm : W*(1-c^2)=r^3*(D c)^2) :
    RatioRadial.Frame (cosine D c) a b c d (b+e) (b-e) (a-d+(b-e)*c) r (D c) W z y := by
  refine ⟨m.law.scale _,inv_mul_cancel₀ n,?_,rfl,by ring,l,n,m.size,hm,?_,?_,?_,?_⟩
  · apply mul_left_cancel₀ n
    rw [clock n]
    linear_combination -hz
  · apply mul_right_cancel₀ l
    linear_combination 2*y*hm+2*r*D c*hy+m.transport f j
  · apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 m.size) n)
    linear_combination 2*(b+e)*hy+m.tangent-(a-d+(b-e)*c)*r*hz-
      r^2*clock n (a-d+(b-e)*c)
  · rw [hy,mul_assoc (2*r),clock n]
    exact m.torque
  · rw [hz,mul_assoc (4*r^2),clock n]
    have p : 4*r^2*(1-c^2)*(U ⋆₃ U-(D r)^2)=r^4*(D c)^2*(1-2*y)^2:=by
      rw [m.planar_left f,←hy]
      ring
    apply mul_left_cancel₀ (mul_ne_zero m.size l)
    linear_combination p-4*r*(1-c^2)*m.first-r*(1-2*y)^2*hm

end
end Three.RatioMotion
