import TurnTwinDerivative

/-! The energy law transfers divisibility to the scaled angular quantity. -/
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
lemma metric_diff {x y : E} (u : Agree P W x y) :
    Agree P W (metric (P.i γ) z x) (metric (P.i γ) z y) := by
  have n:=Agree.same W (TurnZero.gap v).reg
  have a:=Agree.same W (v.data.vanish.pow 2).reg
  have two : Value P 2 (2:K) := by simpa using P.nat 2
  exact ((((a.add (Agree.same W ((P.const γ).sub P.one).reg)).mul n).mul u.sq).sub
    ((((Agree.same W two.reg).mul a).mul n).mul u)).add (Agree.same W (v.data.vanish.pow 4).reg)

include v' n n' in
theorem energy (a : Agree P W (U z w) (U z w')) (g : W≠0) :
    Agree P W (B z b) (B z b') := by
  have m:=metric_diff v (joint v v' n n' a g)
  have s:=metric_at v (pole_order v n)
  have s':=metric_at v' (pole_order v' n')
  have f:=mul_ne_zero (neg_ne_zero.mpr v.gap) (by norm_num : (-3:K)^2≠0)
  have t:=pole_unit v n
  have t':=pole_unit v' n'
  have j:=polar_ne v
  have z₀:=v.data.vanish
  have c:= (Agree.same W ((P.const h).mul (z₀.pow 6)).reg).div a.sq
    (t.pow 2) (t'.pow 2) (pow_ne_zero _ j) (pow_ne_zero _ j)
  have d:= (Agree.same W ((z₀.pow 3).add ((P.const e).mul (z₀.pow 2))).reg).div a t t' j j
  have two : Value P 2 (2:K) := by simpa using P.nat 2
  have y:=((Agree.same W (two.mul (P.const γ)).reg).mul (c.add d)).sub
    (Agree.same W (cost_at v).reg)
  rw [←pole_energy v,←pole_energy v'] at y
  have y₁:=y.div m s s' f f
  rw [mul_div_cancel_right₀ _ (s.ne f),mul_div_cancel_right₀ _ (s'.ne f)] at y₁
  exact y₁

end
end Three.TurnTwin
