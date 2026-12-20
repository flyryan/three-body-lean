import LineMeanFinal

/-! The second derivative of the exact mean with respect to the shape. -/
namespace Three.LineEuler
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineTrial LineAverage LineChart LinePolynomial LineBranch LineMean LineBalance
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {D : E → E} {s z x : E} {i : K →+* E} {a b c U V t w : K}
  {F X A : Fin (n+1) → E}


omit [CharZero E] in
theorem double (d : Law D) (h : D s=1) (n : s≠0) (m : D x=0) :
    D (D (x/s)) = 2*x/s^3 := by
  rw [div_eq_mul_inv,prodD d,m,zero_mul,zero_add,LineResidue.inv d n,h,
    prodD d,m,zero_mul,zero_add,neg_one_mul,d.neg,sq,prodD d,LineResidue.inv d n,h]
  field_simp
  ring

omit [CharZero E] in
theorem square (d : Law D) (h : D s=1) (m : D x=0) :
    D (D (x*s^2)) = 2*x := by
  rw [sq,prodD d,m,zero_mul,zero_add,prodD d s s,h,one_mul,mul_one,prodD d,
    m,zero_mul,zero_add,d.add,h]
  ring

omit [CharZero E] in
theorem linear (d : Law D) (h : D s=1) (m : D x=0) : D (D (x*s)) = 0 := by
  rw [prodD d,h,m,mul_one,zero_mul,zero_add,m]

omit [CharZero K] [CharZero E] in
theorem ddform (t : Charts i D s) (a b c w U V : K) :
    D (D (form i s a b c w U V)) =
      2*i (2*(a+b)) + 2*i (2*(b+c))/s^3+2*i (LineWall.cap a c w)/(1+s)^3 := by
  have h : D (1+s)=1 := by rw [t.law.add,t.law.one,t.step,zero_add]
  unfold form
  simp only [t.law.add]
  rw [square t.law t.step (t.fixed _),linear t.law t.step (t.fixed _),t.fixed V,t.law.zero,
    double t.law t.step t.nonzero (t.fixed _),double t.law h t.next (t.fixed _)]
  ring

end
end Three.LineEuler
