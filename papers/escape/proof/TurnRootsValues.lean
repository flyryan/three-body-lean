import TurnRootsRegular

/-! Read both equations at the common place. -/
namespace Three.TurnRoots
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnAway TurnZero
variable (v : Near P D z w b e γ T S h)
include v


omit [CharZero K] in
theorem read (n : w∈P.S) (p : Value P (ratio (logD D z) w) a) (k : Value P (L z w b) c) :
    (1+a)*c=16 ∧ c*(2*a-a^2)+8*a=0 := by
  have d:=v.data.vanish
  have t:=quiet_torque v n
  have two : Value P 2 (2:K):=by simpa using P.nat 2
  have j:=v.data.quiet.small _ k.reg
  rw [first v] at j
  have f:=j.unique (((P.one.add p).mul k).add (two.mul t))
  have vel:=((TurnZero.gap v).mul (((v.data.quiet.small _ p.reg).add (p.pow 2)).sub p)).add p
  have eqn:=(k.mul vel).add (((TurnZero.gap v).mul p).mul t)
  change Value P (L z w b*kinetic z (ratio (logD D z) w) (logD D z (ratio (logD D z) w))+
      N z*ratio (logD D z) w * TurnZero.torque z (U z w) (spin (P.i T) (P.i S) z)) _ at eqn
  rw [TurnZero.second v] at eqn
  have g:=eqn.unique (((d.pow 5).add ((P.const e).mul (d.pow 2))).sub
    (((P.const T).mul (d.pow 2)).mul (mild v n)))
  constructor
  · linear_combination -f
  · linear_combination g

omit v [CharZero E] in
theorem solve (t : (1+a)*c=16) (u : c*(2*a-a^2)+8*a=0) :
    a=0 ∧ c=16 ∨ a=5 ∧ c=8/3 := by
  have f : a*(a-5)=0 := by
    linear_combination (2*a-a^2)/8*t-(1+a)/8*u
  rcases mul_eq_zero.mp f with j|j
  · left
    exact ⟨j,by simpa [j] using t⟩
  · have eq:=sub_eq_zero.mp j
    rw [eq] at t
    exact .inr ⟨eq, by linear_combination t/6⟩

end
end Three.TurnRoots
