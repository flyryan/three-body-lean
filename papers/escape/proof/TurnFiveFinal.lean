import TurnFiveQuadratic

/-! First cubic forcing from the scaled transport. -/
namespace Three.TurnFive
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
include v


include p g k in
theorem first_force : Value P
    ((Hz (xx) - 6*(xx) - 8/3*(yy))/z^3) 2 := by
  have d:=v.data.vanish
  obtain ⟨s,r⟩:=second_order v g p k
  have two : Value P 2 (2:K):=by simpa using P.nat 2
  have n:=((d.mul s.val).mul r.val).add (two.mul (P.one.sub ((spin_at v).mul g)))
  simp only [zero_mul,mul_zero,sub_zero,mul_one,zero_add] at n
  convert n using 1
  have l:=first v
  rw [one_mul,rhs] at l
  rw [l]
  field_simp [v.data.nz]
  ring

end
end Three.TurnFive
