import IsoBinetTilt

/-! Eliminating inverse radius from the polar equations. -/
namespace Three.IsoBinet
noncomputable section
open IsoOrder
variable {E : Type*} [Field E] {D : E → E} {v z b R t κ c L w A q : E}


lemma clock (d : Law D) (k : D c=0) (j : D v=c-v^2) (e : q*(v^2-c)=1) :
    D q=2*v*q ∧ D (D q)=2+4*c*q := by
  have a:=congrArg D e
  rw [prodD d,d.sub,sq,prodD d,k,j,d.one] at a
  have p : D q=2*v*q:=by
    apply mul_right_cancel₀ (right_ne_zero_of_mul_eq_one e)
    linear_combination a
  refine ⟨p,?_⟩
  rw [p,prodD d,prodD d,LineWall.digit d,p,j]
  linear_combination 2*e

theorem sweep (d : Law D) (k : D c=0) (j : D v=c-v^2) (e : q*(v^2-c)=1)
    (f : D L=0) (l : L≠0) (t : D (D R)+R=L*(1+κ*b))
    (y : 2*R=L*q*(1-b)) :
    1+4*c=D (D b)+4*v*D b+(2*(1+κ)*(v^2-c)+1+4*c)*b := by
  obtain ⟨u,s⟩:=clock d k j e
  have r := congrArg D y
  rw [prodD d,LineWall.digit d,zero_mul,zero_add,prodD d,prodD d,f,zero_mul,zero_add,
    d.sub,d.one,zero_sub] at r
  have z:=congrArg D r
  simp only [prodD d,LineWall.digit d,f,d.sub,d.one,d.neg,d.add] at z
  rw [s,u] at z
  apply mul_left_cancel₀ l
  apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one e)
  linear_combination -z-y+2*t-2*L*(1+κ)*b*e

end
end Three.IsoBinet
