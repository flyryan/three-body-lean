import LineBinaryOrders

/-! Eliminate the gap velocity in the logarithmic equation at a binary point. -/
namespace Three.LineBinary
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame
variable {K E : Type*} [Field K] [Field E]
  {P : LineValue.Point K E} {H : E → E} {z A L r C f Q : E} {d q : K}


def op (H : E → E) (C Q L : E) :=
  L*(H (H L)-3*H L+2*L)-C*(H L-L)-Q*L+2*C^2

theorem equation (l : Law H) (hh : H (2:E) = 0) (b : Scale H (-1) A L r C f)
    (g : Q=2*H C-4*C-f) : op H C Q L = 0 := by
  have e : H L-L=2*C-A := by linear_combination b.second
  have j := congrArg H e
  rw [l.sub,l.sub,prodD l,hh] at j
  unfold op
  rw [g]
  linear_combination L*j - (2*L+C)*e - L*b.first + C*b.factor

theorem binary_eq (H : E → E) (d : Law H) (u : H z=1)
    (s : LineValue.System H r A L f C) (Q : E) (v : Q=z^3*(2*H C-f)) :
    op (logD H z) (z^2*C) Q (z*L) = 0 := by
  refine equation (logD_law d z) ?_ (s.binary d u) ?_
  · have t : H 1=0 := by simpa using (prodD d 1 1).symm
    rw [logD,←one_add_one_eq_two,d.add,t,zero_add,mul_zero]
  rw [v,logD,prodD d,sq,prodD d,u]
  ring

end
end Three.LineBinary
