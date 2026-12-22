import IsoTurnClock

/-! The mixed acceleration controls the unnormalized slope and its second derivative. -/
namespace Three.IsoTurn
noncomputable section
open IsoBinet
variable {E : Type} [Field E] {F : E → E} {B H U W : V E}
  {s q t x r M κ j : E}


variable (a : Frame F B H U W s q t x)
include a

theorem Frame.rate [CharZero E] (h : j^2=spinSq B U) (n : j≠0) (b : t≠0) :
    angle F x j (slope U H t j)=x^2*(U ⋆₃ W)/(t*j^2) := by
  have y : F (t*j)=0:=by rw [prodD a.law,a.fixed,a.spin h n,zero_mul,mul_zero,zero_add]
  rw [angle,slope,divided a.law y (mul_ne_zero b n),a.first_rate]
  field_simp

theorem Frame.gap [CharZero E] (h : j^2=spinSq B U) (n : j≠0) (b : t≠0) :
    2*j^2*angle F x j (slope U H t j)= -(q-s)*x^4 := by
  rw [a.rate h n b]
  field_simp
  linear_combination x^2*a.second

theorem Frame.differential [CharZero E] :
    F (x^2*(U ⋆₃ W))=x^2*(q-s)*(U ⋆₃ H) := by
  rw [prodD a.law,a.second_rate,a.radius,sq x,prodD a.law]
  linear_combination x*F x*a.second

theorem Frame.curve [CharZero E] (h : j^2=spinSq B U) (n : j≠0) (b : t≠0) :
    let v:=slope U H t j
    let D:=angle F x j
    D (D v)= -2*D v*v := by
  have z : F (t*j^2)=0:=by rw [sq,prodD a.law,prodD a.law j,a.spin h n,a.fixed];ring
  have g:=a.gap h n b
  have r : angle F x j (slope U H t j)= -(q-s)*x^4/(2*j^2) :=
    (eq_div_iff (mul_ne_zero two_ne_zero (pow_ne_zero _ n))).mpr ((mul_comm _ _).trans g)
  intro v D
  change angle F x j (angle F x j (slope U H t j))= -2*angle F x j (slope U H t j)*_
  rw [a.rate h n b,angle,divided a.law z (mul_ne_zero b (pow_ne_zero _ n)),a.differential,
    ←a.rate h n b,r]
  unfold v slope
  field_simp

end
end Three.IsoTurn
