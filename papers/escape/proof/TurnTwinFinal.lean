import TurnTwinEnergy

/-! At a common place at most one distinct inverse size has a pole. -/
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


include v' n n' in
theorem unique : w=w' := by
  suffices j : U z w=U z w' from mul_left_cancel₀ (pow_ne_zero 3 v.data.nz) j
  by_contra l
  let W:=U z w-U z w'
  have g : W≠0 := sub_ne_zero.mpr l
  have u : Agree P W (U z w) (U z w') :=
    original (pole_unit v n).reg (pole_unit v' n').reg l
  have f:=energy v v' n n' u g
  have four : Value P 4 (4:K):=by simpa using P.nat 4
  have j:=u.mul ((f.deriv v.data g).add ((Agree.same W four.reg).mul f))
  have q:=spin_at v
  have k:=coincide (x:=U z w) (x':=U z w') (z:=z^2) (q.mul (by simpa using P.nat 2 : Value P 2 (2:K)))
    (mul_ne_zero (distinct v) (by norm_num)) (by simpa using v.data.vanish.pow 2)
    (j.mul (Agree.same W P.one.neg.reg))
    (by linear_combination 2*turn v-2*turn v')
  exact l k

end
end Three.TurnTwin
