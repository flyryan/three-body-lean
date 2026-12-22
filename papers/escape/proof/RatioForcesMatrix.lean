import RatioForcesLimits

/-! Verification of the leading balance from the Newtonian coefficients. -/
namespace Three.RatioForces
noncomputable section
open Three RatioLocal RatioShape RatioScale RatioMotion
variable {E : Type} [Field E] [CharZero E] {D F : E → E}
  {a b c d e r l w z A C δ J W η s c₀ a₀ δ₀ : E} {X Y U P : V E} {k u v L : E} {g : Clock D s}


lemma Parameters.limits (p : Parameters D k u v L) (g : Clock D s)
    (t : s^2+2*L*c=1+L^2) :
    Limits g c (eta L s) (s^3*aa k u v s) (s^3*dd k u v L s)
      (s^3*(bb v L s+ee u L s)) (s^3*(bb v L s-ee u L s))
      (s^3*(aa k u v s-dd k u v L s+(bb v L s-ee u L s)*c))
      (center L) (lead u v L) (offset u v L) := by
  obtain ⟨x,y,i,j⟩:=p.rows g
  obtain ⟨h,r⟩:=p.angle g t
  refine ⟨h,r,⟨_,x⟩,⟨_,j⟩,?_,⟨v*L-u/L,?_⟩,?_,p.positive,mul_ne_zero p.gap p.positive,?_,?_⟩
  · rw [mul_add,lead]
    exact y.add i
  · rw [mul_sub]
    exact y.sub i
  · rw [mul_add,mul_sub,←mul_assoc (s^3) (bb v L s-ee u L s),mul_sub,
      ←offset_formula p.nz]
    exact (x.sub j).add ((y.sub i).mul h)
  · rw [center_square p.nz]
    exact neg_ne_zero.mpr (pow_ne_zero _ p.gap)
  · rw [center_square p.nz,offset]
    ring

end
end Three.RatioForces
