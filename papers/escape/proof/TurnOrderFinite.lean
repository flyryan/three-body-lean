import TurnOrderFork

/-! The two shape equations in logarithmic derivatives at a finite place. -/
namespace Three.TurnOrder
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b e γ T S h z x y : E} {q m : ℚ}


def force (R w e T : E) := (R^3+e)/w-T*R^3
def body (H : E → E) (p l : E) := H p+p^2-p+p*l/2

omit [CharZero E] [CharZero K] in
theorem second (u : Data P (logD D z) z) (n : w≠0) :
    logD D z (ratio (logD D z) w) + ratio (logD D z) w^2-ratio (logD D z) w =
      z^2*D (D w)/w := by
  let H:=logD D z
  have l : Law H:=u.law
  have h : H z=z:=u.hz
  have k : H (H w)=H w+z^2*D (D w) := by
    change H (z*D w)=_
    rw [prodD l,h]
    unfold H logD
    ring
  change H (ratio H w) + ratio H w^2-ratio H w=_
  rw [ratio,IsoRatio.quotient l n,k]
  field_simp
  ring

omit [CharZero K] in
theorem finite (u : Data P (logD D z) z)
    (a : TurnShape.System D R w b e γ T S h) :
    N R*R*body (logD D z) (ratio (logD D z) w) (ratio (logD D z) b)+
      z*ratio (logD D z) w=z^2/b*force R w e T := by
  rw [body,second u a.nw,ratio,ratio,logD,logD,force]
  field_simp [a.nb,a.nw]
  linear_combination 2*z^2*a.radial

end
end Three.TurnOrder
