import LineTrialShape

/-! The exact cubic remainder of the smaller leading branch. -/
namespace Three.LineTrial
noncomputable section
open ZPlane LogPole LineValue LineTame LineBinary
variable {K E : Type*} [Field K] [Field E] [CharZero E]
  {P : LineValue.Point K E} {H : E → E} {z L C Q U V : E} {d g j c q X Y : K}


def trial (P : LineValue.Point K E) (d g Y : K) (z : E) :=
  P.i (d/2)+P.i (-g)*z+P.i Y*z^2

def rem (P : LineValue.Point K E) (d g j Y : K) (z U V : E) :=
  -(7/2:E)*P.i d*U + 2*mid P j z U * (pre P g j z U+P.i g) +
    (P.i g-pre P g j z U)*P.i Y - V*trial P d g Y z

def witness (d g j c q : K) := 4*g*j-(7*c+q)*d/2

theorem trial_op (u : Data P H z) (C Q : E) :
    op H C Q (trial P d g Y z) =
      (P.i d-Q)*trial P d g Y z+C*(P.i (d/2)-P.i Y*z^2)+2*C^2 := by
  have r : H (trial P d g Y z)=P.i (-g)*z + 2*P.i Y*z^2 := by
    unfold trial
    rw [u.law.add,u.law.add,u.fixed,prodD u.law,u.fixed,u.hz,prodD u.law,u.fixed,sq,prodD u.law,u.hz]
    ring
  have two' : H 2=0 := by simpa only [map_ofNat] using u.fixed 2
  unfold op
  rw [r,u.law.add,prodD u.law,u.fixed,u.hz,prodD u.law,prodD u.law,two',u.fixed,sq,prodD u.law,u.hz]
  unfold trial
  rw [map_div₀,map_ofNat]
  ring

theorem Jet.remainder (t : Jet P z C Q U V d g j c q) (u : Data P H z)
    (h : 4*d*Y=2*g^2-7*d*j) :
    op H C Q (trial P d g Y z)/z^3 = rem P d g j Y z U V := by
  have p := congrArg P.i h
  simp only [map_mul,map_sub,map_pow,map_ofNat] at p
  rw [div_eq_iff (pow_ne_zero _ u.nz),trial_op u,t.force,t.slope]
  unfold rem pre mid trial
  simp only [map_div₀,map_neg,map_ofNat]
  linear_combination -z^2*p/2

end
end Three.LineTrial
