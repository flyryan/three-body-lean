import LineAdjoinFinal

/-! The acceleration and its shape derivative cannot be parallel identically. -/
namespace Three.LineWedge
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineBalance LineAverage
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {a b c : K}
  {s x A B : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E}


def wedge (D : E → E) (P F : E) := D F * P - F*(D P+F)

omit [CharZero E] in
theorem rate {a b c : E} (l : Law D) (h : D s=1) (o : s≠0) (p : 1+s≠0)
    (x : D a=0) (y : D b=0) (z : D c=0) :
    D (LineBalance.first a b c s)=2*c*((1+s)⁻¹^3-s⁻¹^3) := by
  unfold LineBalance.first Δ
  simp only [one_div,←inv_pow]
  simp only [sq]
  simp only [l.add,l.sub,l.neg,prodD l,LineResidue.inv l o,LineResidue.inv l p,l.one,x,y,z,h]
  ring

omit [CharZero E] in
theorem identity {a b c : E} (l : Law D) (h : D s=1) (o : s≠0) (p : 1+s≠0)
    (x : D a=0) (y : D b=0) (z : D c=0) :
    wedge D (turn a b c s) (LineBalance.first a b c s) =
        2*(a+b+c)*(a*s^3+b*(1+s)^3+c)/(s^3*(1+s)^3) := by
  rw [wedge,LineForce.rate l h o p x y z,rate l h o p x y z]
  unfold LineBalance.slope turn LineBalance.first LineBalance.second Δ
  field_simp
  ring

end
end Three.LineWedge
