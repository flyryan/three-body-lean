import TurnOddMetric

/-! A cancellation leaves the cubic coefficient of the scaled angular quantity independent of the energy. -/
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


theorem height_three :
    Odd P z bz b₀ (-S/36) := by
  have d : -(γ-1)*9≠0:=mul_ne_zero (neg_ne_zero.mpr v.gap) (by norm_num)
  have m:=metric_three v n
  have k:=(numerator v n).div m v.data d
  have r:=(m.get.choose_spec.base v.data).ne d
  rw [mul_div_cancel_right₀ _ r] at k
  have j:=distinct v
  have f:=v.gap
  convert k using 1
  · rw [height]
    field_simp
  · rw [polar]
    field_simp
    ring

end
end Three.TurnOdd
