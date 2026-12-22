import LineComplexRoots

/-! A quadratic choice gives a genuine nonreal test of the Euler equation. -/
namespace Three.LineComplex
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame LineTrial LineAverage LineChart LinePolynomial LineBranch LineMean LineBalance
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {D : E → E} {s : E} {i : K →+* E} {a b c : ℝ} {w : ℚ}
  {A B R t U V : K} {F X Y : Fin (n+1) → E} {k : ℝ →+* K}


def quartic (A B t : K) :=
  (A+B)*(1+t)^4-B*t*(1+t)^2+A*t^2

omit [CharZero K] in
theorem lift_factor (r : (A+B)*R^2-B*R+A=0) (h : (1+t)^2=t*R) :
    quartic A B t=0 := by
  unfold quartic
  rw [show 4=2*2 by decide,pow_mul,h]
  linear_combination t^2*r

omit [CharZero K] in
theorem factor (o : t≠0) (p : 1+t≠0) (h : quartic A B t=0) :
    turn A B A t=0 := by
  have e : t^2*(1+t)^2*turn A B A t=(t-1)*quartic A B t := by
    unfold turn LineBalance.first LineBalance.second Δ quartic
    field_simp
    ring
  rw [h,mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (pow_ne_zero _ o) (pow_ne_zero _ p))

theorem direction [IsAlgClosed K] (ha : 0<a) (hb : 0<b) (l : 2*b<a) (k : ℝ →+* K) :
    ∃ t R : K, t≠0 ∧ 1+t≠0 ∧ turn (k a) (k b) (k a) t=0 ∧
      quartic (k a) (k b) t=0 ∧ (1+t)^2=t*R ∧ ∀ x : ℝ, R≠k x := by
  obtain ⟨R,r,n⟩ := outside ha hb l k
  obtain ⟨t,h,o,p⟩ := lift R n
  have g := lift_factor r h
  exact ⟨t,R,o,p,factor o p g,g,h,n⟩

end
end Three.LineComplex
