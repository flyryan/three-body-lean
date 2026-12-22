import TurnFiveFinal

/-! Decompose the cubic forcing into a regular term and products with a spare parameter. -/
namespace Three.TurnCubic
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnAway TurnZero TurnRoots TurnLeading
variable {W : E} {i j l o : K}
local notation "Hz" => logD D z
local notation "pt" => ratio (logD D z) w
local notation "Atz" => L z w b
local notation "tz" => spin (P.i T) (P.i S) z
variable (v : Near P D z w b e γ T S h)
  (g : Value P w 0) (p : Value P (ratio (logD D z) w) 5) (k : Value P (L z w b) (8/3))
local notation "xx" => Atz - 8/3
local notation "yy" => pt - 5
open TurnFive
include v


omit [CharZero K] in
lemma identity :
    (-8/3*Hz (yy)-(40/3)*(yy)-15*(xx)-(P.i e-40/3)*z^2)/z^3 =
      z*((-((xx)/z^2)*N z-8/3)*(Hz (yy)/z^2)+
        (8-8/3*(pt+4-(yy)/z^2))*((yy)/z^2)+
        (-(pt^2-pt)+(pt+3)*((yy)/z^2))*((xx)/z^2))+tail z pt tz (P.i T) w := by
  have t:=TurnFive.second v
  simp only [TurnFive.right,TurnFive.left,N] at t ⊢
  field_simp [v.data.nz]
  linear_combination 3*t

end
end Three.TurnCubic
