import TurnCubicForcing

/-! Subtract the forced quadratic before comparing the cubic orders. -/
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
local notation "u₁" => (xx) - P.i (ax e)*z^2
local notation "u₂" => (yy) - P.i (byy e)*z^2
include v


omit [CharZero K] [CharZero E] in
lemma quad (r : K) : Hz (P.i r*z^2)=2*P.i r*z^2 := by
  rw [prodD v.data.law,v.data.fixed,powerD v.data.law,v.data.hz]
  norm_num
  ring

omit [CharZero K] in
lemma shift₁ :
    Hz (u₁)-6*(u₁)-8/3*(u₂) = Hz (xx)-6*(xx)-8/3*(yy) := by
  rw [v.data.law.sub,quad v]
  simp only [ax,byy,map_sub,map_div₀,map_ofNat,map_mul]
  ring

omit [CharZero K] in
lemma shift₂ :
    -8/3*Hz (u₂)-40/3*(u₂)-15*(u₁) =
      -8/3*Hz (yy)-(40/3)*(yy)-15*(xx)-(P.i e-40/3)*z^2 := by
  rw [v.data.law.sub,quad v]
  simp only [ax,byy,map_sub,map_div₀,map_ofNat,map_mul]
  ring

end
end Three.TurnCubic
