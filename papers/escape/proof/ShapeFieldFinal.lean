import ShapeFieldBasic

/-! Arithmetic operations use the compositum of the two finite supporting fields. -/
namespace Three.ShapeField
noncomputable section
open Three RatioLocal SpaceLift LineValue LineTame LineAdjoin LineChart LinePolynomial ShapeRoot 
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s}
  {j : FieldOf (LineFlex.constants G.law) →+* E} 


lemma finite [CharZero E] [IsAlgClosed E] (m : Param (LineFlex.constants G.law).subtype s j)
    (p : At G x a) : Later (Seen G j x a) := by
  induction p with
  | basic f => exact rational f
  | root h _ _ => exact radical m h
  | add _ _ h t =>
    apply (h.and t).imp
    rintro S ⟨x₀,y₀⟩ P u f
    obtain ⟨a,i,b,r,c⟩:=x₀ P u f
    obtain ⟨d,v,e,l,w⟩:=y₀ P u f
    refine ⟨a+d,?_,b+e,?_,c.add w⟩
    · rw [map_add,map_add,i,v]
    rw [map_add,r,l]
  | sub _ _ h t =>
    apply (h.and t).imp
    rintro S ⟨x₀,y₀⟩ P u f
    obtain ⟨a,i,b,r,c⟩:=x₀ P u f
    obtain ⟨d,v,e,l,w⟩:=y₀ P u f
    refine ⟨a-d,?_,b-e,?_,c.sub w⟩
    · rw [map_sub,map_sub,i,v]
    rw [map_sub,r,l]
  | mul _ _ h t =>
    apply (h.and t).imp
    rintro S ⟨x₀,y₀⟩ P u f
    obtain ⟨a,i,b,r,c⟩:=x₀ P u f
    obtain ⟨d,v,e,l,w⟩:=y₀ P u f
    refine ⟨a*d,?_,b*e,?_,c.mul w⟩
    · rw [map_mul,map_mul,i,v]
    rw [map_mul,r,l]
  | div _ _ n h t =>
    apply (h.and t).imp
    rintro S ⟨x₀,y₀⟩ P u f
    obtain ⟨a,i,b,r,c⟩:=x₀ P u f
    obtain ⟨d,v,e,l,w⟩:=y₀ P u f
    have r₀:d≠0:=by intro z; apply n; rw [←v,z,map_zero,map_zero]
    refine ⟨a/d,?_,b/e,?_,c.div w r₀⟩
    · rw [map_div₀,map_div₀,i,v]
    rw [map_div₀,r,l]

end
end Three.ShapeField
