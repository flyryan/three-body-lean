import TurnRootsScaled

/-! A pole has order exactly three, after the initial weak estimate. -/
namespace Three.TurnRoots
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnAway TurnZero
variable (v : Near P D z w b e γ T S h)
include v


def polar (T S : K) := -8/(T-S)
def height (γ T S : K) := (γ*T-S)/(9*(γ-1))

omit [CharZero E] in
lemma polar_ne : polar T S ≠ 0 :=
  div_ne_zero (by norm_num) (distinct v)

theorem pole_unit (n : w∉P.S) : Value P (U z w) (polar T S) := by
  have a:=vanishes v n
  have three : Value P 3 (3:K) := by simpa using P.nat 3
  have two : Value P 2 (2:K) := by simpa using P.nat 2
  have eight : Value P 8 (8:K) := by simpa using P.nat 8
  have k:=spin_at v
  have d:=v.data
  have l:=k.add ((d.vanish.mul ((d.quiet.small _ a.reg).add (three.mul a))).div two (by norm_num))
  simp only [zero_mul,zero_div,add_zero] at l
  have u:=l.reduce (distinct v) ((d.vanish.pow 3).sub eight) (by rw [mul_comm,weak_turn v])
  simpa [polar] using u

theorem pole_order (n : w∉P.S) : Value P (ratio (logD D z) w) (-3) := by
  have c:=unit_log v.data (pole_unit v n) (polar_ne v)
  have t : ratio (logD D z) (U z w)=3+ratio (logD D z) w := by
    rw [U,LinePole.product v.data.law (pow_ne_zero 3 v.data.nz) v.state.nw,
      ratio,powerD v.data.law,v.data.hz]
    norm_num
    field_simp [v.data.nz]
  rw [t] at c
  have three : Value P 3 (3:K) := by simpa using P.nat 3
  simpa using c.sub three

end
end Three.TurnRoots
