import TurnLocalFinal

/-! Compact equations for the inverse ratio at infinity. -/
namespace Three.TurnBack
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open LineBranch


def band (z : E) := 1-z^2
def grav (z : E) := 1-8*z^3
def spinBack (z T S : E) := T-S*z^4/(band z)^2
def drive (z T S w : E) := grav z/w-spinBack z T S
def pullBack (z e T w : E) := (1+e*z^3)/w-T
def row (H : E → E) (z q : E) := band z*(H q+q^2+q)-z^2*q
def mass (z γ q : E) := (band z*q+1)^2+γ*z^2*band z*q^2
def pay (z e γ T S h w : E) :=
  2*γ * (h/w^2 + (1+e*z)/w)-γ*T-S*z^2/band z

structure Remote (P : LineValue.Point K E) (H : E → E) (z w b : E) (e γ T S h : K) : Prop where
  data : Data P H z
  nw : w≠0
  nb : b≠0
  nn : band z≠0
  axis : TurnAway.Axis T S
  ng : γ≠0
  nores : e+80≠0
  speed : H b-2*b= -2*drive z (P.i T) (P.i S) w
  radial : b*row H z (ratio H w) - band z*ratio H w*drive z (P.i T) (P.i S) w=
    pullBack z (P.i e) (P.i T) w
  level : b*mass z (P.i γ) (ratio H w) =
    z^2*pay z (P.i e) (P.i γ) (P.i T) (P.i S) (P.i h) w

omit [CharZero K] [CharZero E] in
theorem reverse (g : R≠0) (x : E) : logD (reverseD D R) R⁻¹ x= -R*D x := by
  unfold logD reverseD
  field_simp

omit [CharZero K] [CharZero E] in
theorem norm (g : R≠0) : band R⁻¹=N R/R^2 := by
  rw [band,N]
  field_simp

end
end Three.TurnBack
