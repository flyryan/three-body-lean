import TurnShapeTorque

/-! The radial equation without dividing by a radial velocity. -/
namespace Three.TurnShape
noncomputable section
open ZPlane LogPole LinePole IsoRatio TurnMotion
variable {E : Type*} [Field E] {F D : E → E} {x y u v d α β γ P Q e T S R w b J s : E}


variable [CharZero E]

theorem factor (l : Law D) (ax : D α=0) (step : D R=1)
    (sq : s^2*R^2=α*b*N R) :
    s*D s*R^3=α*(N R*R*D b/2+b) := by
  have h:=congrArg D sq
  rw [N,prodD l,powerD l,powerD l,step,prodD l,prodD l,ax,l.sub,powerD l,step,l.one] at h
  norm_num at h
  rw [N]
  unfold N at sq
  linear_combination (R/2)*h - sq

theorem radial (l : Law D) (ax : D α=0) (step : D R=1) (r : R≠0)
    (na : α≠0) (sq : s^2*R^2=α*b*N R)
    (left : u= -s*D w) (acc : s*D u=α*(-1-e/R^3+T*w)) :
    b*(N R*R*D (D w)+D w)+N R*R*D b*D w/2=R^3+e-T*R^3*w := by
  have t:=factor l ax step sq
  rw [left,prodD l,l.neg] at acc
  have a : s*(-D s*D w+ -s*D (D w))*R^3=α*(-R^3-e+T*w*R^3) := by
    rw [acc]
    field_simp [r]
  apply mul_left_cancel₀ na
  linear_combination -a - D w*t - R*D (D w)*sq

end
end Three.TurnShape
