import RatioMotionChange

/-! A contradictory force balance for planar trajectories of two vectors with equal lengths. -/
namespace Three.RatioMotion
noncomputable section
open Three RatioLocal RatioShape RatioScale RatioRadial
variable {E : Type} [Field E] [CharZero E] {D F : E → E}
  {a b c d e r l w z A C δ J W η s c₀ a₀ δ₀ : E} {X Y U P : V E} {y : E} {g : Clock F s}


theorem Motion.exclusion (m : Motion D X Y U P a b e d r c)
    (f : (X ×₃ Y) ⋆₃ U=0) (j : (X ×₃ Y) ⋆₃ P=0)
    (n : D c≠0) (l : Change g (cosine D c) η)
    (q : Limits g c η (s^3*a) (s^3*d) (s^3*(b+e)) (s^3*(b-e))
      (s^3*(a-d+(b-e)*c)) c₀ a₀ δ₀) : False := by
  have b₁:=((digit g).1.sub (q.shape.pow 2)).ne q.spread
  have h:=mul_ne_zero m.size n
  have k:=mul_ne_zero (pow_ne_zero 2 m.size) n
  have hz : r*D c*(D r/(r*D c))=D r:=by rw [mul_div_cancel₀ _ h]
  have hy : r^2*D c*(impulse X Y U P/(r^2*D c))=impulse X Y U P:=by
    rw [mul_div_cancel₀ _ k]
  have hw:=div_mul_cancel₀ (r^3*(D c)^2) b₁
  exact (m.frame f j n b₁ hz hy hw).impossible l q

end
end Three.RatioMotion
