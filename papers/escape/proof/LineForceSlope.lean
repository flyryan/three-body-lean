import LineTrialFinal

/-! The shape derivative of the torque and the combination entering the second-order equation. -/
namespace Three.LineForce
noncomputable section
open ZPlane LogPole LineValue LineTame LineTrial LineBalance
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {D : E → E} {s z A B x : E} {a b c : K}


def fieldQ (a b c s : E) := 2*LineBalance.slope a b c s-LineBalance.first a b c s

omit [CharZero E] in
theorem split (a b c s : E) :
    fieldQ a b c s = 3*(a+b)+c*Δ s +4*(b+c)/s^3+4*(a+c)/(1+s)^3 := by
  unfold fieldQ LineBalance.slope LineBalance.first
  simp only [div_eq_mul_inv]
  ring

omit [CharZero E] in
theorem rate (l : Law D) (h : D s=1) (n : s≠0) (m : 1+s≠0)
    {A B C : E} (x : D A=0) (y : D B=0) (z : D C=0) :
    D (turn A B C s)=LineBalance.slope A B C s := by
  rw [torque _ _ _ n m]
  simp only [div_eq_mul_inv,←inv_pow]
  simp only [l.add,l.sub,prodD l,
    LineResidue.inv l n,LineResidue.inv l m,l.one,x,y,z,h,sq]
  unfold LineBalance.slope Δ
  field_simp
  ring

omit [CharZero K] [CharZero E] in
theorem fixed (u : Data P (logD D z) z) (a : K) : D (P.i a)=0 :=
  (mul_eq_zero.mp (show z*D (P.i a)=0 from u.fixed a)).resolve_left u.nz

omit [CharZero E] in
theorem scaled (l : Law D) (h : D s=1) (n : s≠0) (m : 1+s≠0)
    {a b c : E} (r : D a=0) (t : D b=0) (v : D c=0) (dz : D z=1)
    (sys : LineValue.System D x A B (LineBalance.first a b c s) (turn a b c s)) :
    LineBinary.op (logD D z) (z^2*turn a b c s) (z^3*fieldQ a b c s) (z*B) = 0 := by
  apply LineBinary.binary_eq D l dz sys
  rw [rate l h n m r t v,fieldQ]

end
end Three.LineForce
