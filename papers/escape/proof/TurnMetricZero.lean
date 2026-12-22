import TurnMetricUnit

/-! The cleared energy coefficient cannot vanish at a unit. -/
namespace Three.TurnMetric
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial LineAdjoin
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {β : E} {q : ℚ}


def balance (R w e γ T S h : E) := 2*γ*(R*h+(R+e)*w)-R*cost γ T S R*w^2

omit [CharZero E] in
theorem cleared {e γ T S h : E} (p : TurnShape.System D R w β e γ T S h)
    (m : metric γ R (sizeRate D R w)=0) : balance R w e γ T S h=0 := by
  have s:=p.energy
  rw [m,mul_zero] at s
  have t:=(mul_eq_zero.mp s.symm).resolve_left (pow_ne_zero 4 p.nr)
  unfold balance
  field_simp [p.nw,p.nr] at t
  linear_combination t

theorem contradiction (u : Data P (logD D R) R) (n : w≠0)
    (g : γ-1≠0) (y : γ≠0) (a : e≠0)
    (m : metric (P.i γ) R (sizeRate D R w)=0)
    (v : balance R w (P.i e) (P.i γ) (P.i T) (P.i S) (P.i h)=0) : False := by
  obtain ⟨c,nc,x⟩:=unit u n g m
  have gap : Value P (N R) (-1):=by simpa [N] using (u.vanish.pow 2).sub P.one
  have cost₀:=((P.const γ).mul (P.const T)).add
    ((P.const S).div gap (neg_ne_zero.mpr one_ne_zero))
  have two : Value P 2 (2:K):=by simpa using P.nat 2
  have r:=((two.mul (P.const γ)).mul ((u.vanish.mul (P.const h)).add
    ((u.vanish.add (P.const e)).mul x))).sub ((u.vanish.mul cost₀).mul (x.pow 2))
  have j : Value P 0 (2*γ*(e*c)):=by
    rw [←v]
    simpa only [balance,cost,zero_mul,zero_add,sub_zero] using r
  exact mul_ne_zero (mul_ne_zero (by norm_num) y) (mul_ne_zero a nc) (j.unique P.zero)

end
end Three.TurnMetric
