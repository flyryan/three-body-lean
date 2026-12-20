import LineWedgeNonzero

/-! The logarithmic gap derivative determines the two auxiliary variables. -/
namespace Three.LineWedge
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineBalance LineAverage
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {a b c : K}
  {s x A B : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E}


omit [CharZero E] in
theorem product {F P : E} (l : Law D) (r : LineValue.System D x A B F P) :
    (D (ratio D x)-(ratio D x)^2)*B=F-P*ratio D x := by
  have e := r.first
  rw [r.factor,prodD l,r.second,r.factor] at e
  linear_combination e

omit [CharZero E] in
theorem denominator {F P : E} (l : Law D) (r : LineValue.System D x A B F P)
    (v : wedge D P F≠0) : D (ratio D x)-(ratio D x)^2≠0 := by
  intro e
  have g := product l r
  rw [e,zero_mul] at g
  have y := sub_eq_zero.mp g.symm
  apply v
  rw [wedge,y,prodD l,sub_eq_zero.mp e]
  ring

omit [CharZero E] in
theorem recover {F P : E} (l : Law D) (r : LineValue.System D x A B F P)
    (v : wedge D P F≠0) :
    B = (F-P*ratio D x)/(D (ratio D x)-(ratio D x)^2) := by
  rw [←product l r,mul_div_cancel_left₀ _ (denominator l r v)]

end
end Three.LineWedge
