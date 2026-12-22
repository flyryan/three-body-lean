import TurnOddFinal

/-! Odd coefficient in the correction term for the polar torque. -/
namespace Three.TurnFifth
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnZero TurnRoots TurnDiff TurnFlat
variable {i j l k d f : K}
local notation "Hz" => logD D z
local notation "pt" => ratio (logD D z) w
local notation "tz" => spin (P.i T) (P.i S) z
local notation "uz" => U z w
local notation "bz" => B z b
local notation "u₀" => polar T S
local notation "b₀" => height γ T S
variable (v : Near P D z w b e γ T S h) (n : w∉P.S)
open TurnStart
include v


def fifth_term (γ T S : K) :=
   -(TurnStart.slope T S*(-2*S+2*height γ T S)+ polar T S*(-7*S/72))/(T-S)

omit [CharZero K] [CharZero E] in
theorem extra_odd :
    TurnOdd.Odd P z (extra z (P.i S)) (-2*S) 0 := by
  have m:=TurnOdd.factor (P:=P) (z:=z)
  have t:=(TurnOdd.Odd.const P z S).mul ((TurnOdd.Odd.square P z).sub
    (TurnOdd.Odd.const P z 2)) v.data
  have k:=t.div (m.sq v.data) v.data (by norm_num)
  rw [extra]
  simp only [map_ofNat] at k
  convert k using 1 <;> ring

include n in
theorem corr :
    TurnOdd.Odd P z (correction z (P.i S) bz (Hz bz)) (-2*S+2*b₀) (-7*S/72) := by
  have k:=TurnOdd.height_three v n
  have s:=(extra_odd v).add (((k.deriv v.data).add
    ((TurnOdd.Odd.const P z 4).mul k v.data)).div (TurnOdd.Odd.const P z 2) v.data (by norm_num))
  simp only [map_ofNat] at s
  rw [correction]
  convert s using 1 <;> ring

end
end Three.TurnFifth
