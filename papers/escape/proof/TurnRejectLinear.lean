import TurnVoidFinal

/-! A projection onto the resonant derivative. -/
namespace Three.TurnReject
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
  {W : E} {i j l : K}
open TurnBack TurnLimit TurnProduct TurnLeading TurnFlat
variable (v : Remote P H z w b e γ T S h)
local notation "pt" => ratio H w
local notation "wt" => w/z^2
local notation "at₁" => b*w
local notation "X" => (b*w-1/2)
local notation "Y" => (pt-2)
local notation "D₀" => supply z (P.i T) (P.i S) w
local notation "d₀" => (8*z + spinBack z (P.i T) (P.i S)*wt)
local notation "G₀" => (at₁*(pt^2+2*pt)-pt*D₀-pt*d₀+P.i e*z-P.i T*wt)
open TurnVoid
local notation "C₀" => ((24-2*pt)*(spinBack z (P.i T) (P.i S)*wt)+2*at₁*(pt^2+2*pt)-2*pt*D₀-2*P.i T*wt)
local notation "R₀" => (12*X+Y)
include v


omit [CharZero K] in
theorem combine :
    H R₀ - 3*R₀ =
    z^2*C₀ + (192+2*P.i e-16*pt)*z^3 +
    (2*(3-pt)*X*Y - Y^2 + (z^2-2*X*band z)*H Y) := by
  have m : H 12=0:=by simpa [map_ofNat] using v.data.fixed 12
  rw [v.data.law.add,prodD v.data.law,m]
  have g : z^2-2*X*band z = 1-2*(at₁*band z):=by rw [band];ring
  rw [g]
  linear_combination 12*(first_row v)+2*(second_row v)

omit [CharZero K] in
theorem adjust (u : K) :
    H (R₀+P.i u*z^2) - 3*(R₀+P.i u*z^2) =
    z^2*(C₀-P.i u) + (192+2*P.i e-16*pt)*z^3 +
    (2*(3-pt)*X*Y - Y^2 + (z^2-2*X*band z)*H Y) := by
  have s : H (z^2)=2*z^2:=by
    rw [sq,prodD v.data.law,v.data.hz]
    ring
  rw [v.data.law.add,prodD v.data.law,v.data.fixed,s]
  linear_combination combine v

end
end Three.TurnReject
