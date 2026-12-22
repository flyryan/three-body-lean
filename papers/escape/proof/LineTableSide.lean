import LineTableCommon

/-! The two cleared force polynomials and the scaled mean in an adjacent chart. -/
namespace Three.LineTable
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineTrial LineAverage LineChart LinePolynomial LineBranch LineMean LineBalance
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {D H : E → E} {s z : E} {i : K →+* E} {a b c d e f : K}
  {F X A : Fin (n+1) → E} {j : FieldOf K →+* E}


omit [CharZero E] in
theorem side (a b c : E) (o : s≠0) (p : 1+s≠0) :
    LineWall.sideNumerator a b c s = 2*(1+s)^2*(s^2*turn a b c s) ∧
    LineWall.sidePotential a b c s = 2*(1+s)^3*(s^3*LineForce.fieldQ a b c s) := by
  rw [LineForce.split]
  unfold turn LineBalance.first LineBalance.second Δ LineWall.sideNumerator LineWall.sidePotential
  constructor <;> field_simp <;> ring

omit [CharZero K] [CharZero E] in
theorem near_mean (o : s≠0) (p : 1+s≠0)
    (m : avg F=form i s a b c 0 (4*(a+c)) (2*(a+c))) :
    s*avg F=LineWall.sideExpected (i a) (i b) (i c) s := by
  rw [m]
  unfold form LineWall.cap LineWall.sideExpected
  simp only [mul_zero,zero_div,sub_zero,map_mul,map_ofNat,map_add]
  field_simp
  ring

end
end Three.LineTable
