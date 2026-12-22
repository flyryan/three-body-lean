import TurnOddOperations

/-! The inverse-size rate has cubic coefficient minus three eighths. -/
namespace Three.TurnOdd
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K} {i j l k d f : K}
open TurnZero TurnRoots TurnDiff TurnFlat
open TurnStart
local notation "Hz" => logD D z
local notation "pt" => ratio (logD D z) w
local notation "tz" => spin (P.i T) (P.i S) z
local notation "uz" => U z w
local notation "bz" => B z b
local notation "u₀" => polar T S
local notation "b₀" => height γ T S
variable (v : Near P D z w b e γ T S h) (n : w∉P.S)
include v n


def p2 (γ T S : K) := 2*coeff γ T S/polar T S

theorem rate :
    TurnJet.Jet P z pt (-3) (p2 γ T S) (-3/8) := by
  have k:=polar_jet v n
  have j:=((k.deriv v.data).div k v.data (polar_ne v)).sub (TurnJet.Jet.const P z 3)
  change TurnJet.Jet P z (ratio Hz uz-P.i 3) _ _ _ at j
  rw [TurnTwin.rate v,map_ofNat,add_sub_cancel_left] at j
  simp only [zero_div,zero_mul,zero_sub,sub_zero] at j
  rw [p2]
  convert j using 1
  rw [TurnStart.slope,polar]
  have h₁:=distinct v
  field_simp

omit v n [CharZero K] [CharZero E] in
theorem factor : Odd P z (N z) (-1) 0 := by
  simpa only [N,map_one,zero_sub,sub_zero] using (Odd.square P z).sub (Odd.const P z 1)

end
end Three.TurnOdd
