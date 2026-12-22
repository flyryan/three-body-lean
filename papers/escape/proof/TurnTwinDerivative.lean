import TurnDiffFinal

/-! The logarithmic rate inherits divisibility from the scaled inverse size. -/
namespace Three.TurnTwin
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnAway TurnZero TurnRoots TurnDiff
variable {w' b' W : E}
local notation "Hz" => logD D z
local notation "p₁" => ratio (logD D z) w
local notation "p₂" => ratio (logD D z) w'
local notation "tq" => spin (P.i T) (P.i S) z
variable (v : Near P D z w b e γ T S h) (v' : Near P D z w' b' e γ T S h)
  (n : w∉P.S) (n' : w'∉P.S)
include v


omit [CharZero K] [CharZero E] in
lemma rate :
    ratio Hz (U z w)=3+p₁ := by
  rw [U,LinePole.product v.data.law (pow_ne_zero 3 v.data.nz) v.state.nw,
    LinePole.power v.data.law v.data.nz,ratio,v.data.hz,div_self v.data.nz,mul_one]
  norm_num

include v' n n' in
theorem joint (a : Agree P W (U z w) (U z w')) (g : W≠0) :
    Agree P W p₁ p₂ := by
  have f:=(a.deriv v.data g).div a (pole_unit v n) (pole_unit v' n') (polar_ne v) (polar_ne v')
  change Agree P W (ratio Hz (U z w)) (ratio Hz (U z w')) at f
  rw [rate v,rate v'] at f
  have three : Value P 3 (3:K) := by simpa using P.nat 3
  simpa only [add_sub_cancel_left] using f.sub (Agree.same W three.reg)

end
end Three.TurnTwin
