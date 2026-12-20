import LineTableSide

/-! The combined-gap chart with its reversed sign in the cleared denominator. -/
namespace Three.LineTable
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineTrial LineAverage LineChart LinePolynomial LineBranch LineMean LineBalance
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {D H : E → E} {s z : E} {i : K →+* E} {a b c d e f : K}
  {F X A : Fin (n+1) → E} {j : FieldOf K →+* E}


omit [CharZero E] in
theorem far (a b c : E) (o : s≠0) (p : 1+s≠0) :
    LineWall.farNumerator a b c (1+s) = 2*(1-(1+s))^2*((1+s)^2*turn a b c s) ∧
    LineWall.farPotential a b c (1+s) = 2*(1-(1+s))^3*((1+s)^3*LineForce.fieldQ a b c s) := by
  rw [LineForce.split]
  unfold turn LineBalance.first LineBalance.second Δ LineWall.farNumerator LineWall.farPotential
  constructor <;> field_simp <;> ring

omit [CharZero K] [CharZero E] in
theorem far_mean (o : s≠0) (p : 1+s≠0)
    (m : avg F=form i s a b c 0 (4*(a+c)) (2*(a+c))) :
    (1+s)*avg F=LineWall.farExpected (i a) (i b) (i c) (1+s) := by
  rw [m]
  unfold form LineWall.cap LineWall.farExpected
  simp only [mul_zero,zero_div,sub_zero,map_mul,map_ofNat,map_add]
  rw [show 1-(1+s)= -s by ring]
  field_simp
  ring

end
end Three.LineTable
