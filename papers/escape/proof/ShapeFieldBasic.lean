import ShapeFieldSupport

/-! Rational entries come from the base. Only vanishing square roots may need a larger field. -/
namespace Three.ShapeField
noncomputable section
open Three RatioLocal SpaceLift LineValue LineTame LineAdjoin LineChart LinePolynomial ShapeRoot 
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s}
  {j : FieldOf (LineFlex.constants G.law) →+* E} 


lemma poly_mem (m : Param (LineFlex.constants G.law).subtype s j)
    (g : regular G x a) : x∈j.fieldRange := by
  obtain ⟨p,rfl,rfl⟩:=g
  induction p using Polynomial.induction_on' with
  | add _ _ h l => rw [Polynomial.eval₂_add]; exact j.fieldRange.add_mem h l
  | monomial n b =>
    rw [Polynomial.eval₂_monomial]
    exact j.fieldRange.mul_mem (show G.law.ker.subtype b∈j.fieldRange from
      ⟨_,m.base ⟨b.val,b.property⟩⟩)
      (j.fieldRange.pow_mem (show s∈j.fieldRange from ⟨_,m.var⟩) n)

lemma rat_mem [CharZero E] (m : Param (LineFlex.constants G.law).subtype s j)
    (g : at0 G x a) : x∈j.fieldRange := by
  obtain ⟨q,b,k,n,h⟩:=g
  have e:q≠0:=fun r=>n (k.zero r)
  have u:=j.fieldRange.div_mem (poly_mem m h) (poly_mem m k)
  rwa [mul_div_cancel_right₀ _ e] at u

lemma rational (g : at0 G x a) : Later (Seen G j x a) := by
  apply Later.always
  intro S P k _
  obtain ⟨c,w⟩:=k.constants _ (At.basic g).fixed
  exact ⟨c,w,k.read (w.symm ▸ g)⟩

lemma radical [CharZero E] [IsAlgClosed E] (m : Param (LineFlex.constants G.law).subtype s j)
    (p : at0 G (x^2) 0) : Later (Seen G j x 0) := by
  have h:IsAlgebraic j.fieldRange x :=
    IsAlgebraic.of_pow (show 0<2 by decide)
      (isAlgebraic_algebraMap (⟨x^2,rat_mem m p⟩:j.fieldRange))
  apply (Later.elem h).imp
  intro S n P k f
  let y:S:=⟨x,n⟩
  have i:embedding S y=x:=rfl
  obtain ⟨t,l,o⟩:=k.read (a₀:=0) (x:=x^2) (by simpa only [map_zero] using p)
  have g:t=y^2:=(embedding S).injective (by rw [l,map_pow,i])
  rw [g] at o
  exact ⟨0,by rw [map_zero,map_zero],y,i,zero_square f o⟩

end
end Three.ShapeField
