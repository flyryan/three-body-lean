import TurnLimitOrder

/-! When the inverse size is regular, a single residue determines the leading motion. -/
namespace Three.TurnLimit
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnBack
variable (v : Remote P H z w b e γ T S h)
local notation "pt" => ratio H w
include v


theorem finite (u : Value P w⁻¹ a) : Value P b (a-T) := by
  have n : Value P 2 (2:K):=by simpa using P.nat 2
  have f:=n.neg.mul (drive_at v u)
  have r : b∈P.S := by
    exact remains v.data (q:=2) (by simpa using n) (by norm_num) f (by linear_combination v.speed)
  obtain ⟨l,y⟩:=v.data.full b r
  have k:=(v.data.quiet.small b r).sub (n.mul y)
  rw [v.speed] at k
  have d : l=a-T := by linear_combination -1/2*(k.unique f)
  exact d ▸ y

theorem sign (p : Value P pt r) (u : Value P w⁻¹ a) :
    (a-T)*(r^2-1)=0 := by
  have k:=((finite v u).mul (row_at v p)).sub
    (((band_at v).mul p).mul (drive_at v u))
  rw [v.radial] at k
  linear_combination k.unique (pull_at v u)

end
end Three.TurnLimit
