import TurnSimpleUnit

/-! With a rotating base the energy directly bounds the squared correction. -/
namespace Three.TurnSimple
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnBack TurnLimit
variable (v : Remote P H z w b e γ T S h)
local notation "pt" => ratio H w
local notation "zM" => mass z (P.i γ) (ratio H w)
include v


theorem singular (p : Value P pt (-1)) : w∉P.S := by
  intro n
  obtain ⟨c,k⟩:=v.data.full w n
  have u : Value P pt (((-1:ℚ)):K):=by simpa using p
  rcases fork v.data v.nw u k with s|s <;> norm_num at s

theorem base (p : Value P pt (-1)) (nt : T≠0) :
    Value P (zM/z^2) γ := by
  have n:=singular v p
  have k:= (pole v (q:= -1) (by simpa using p) n nt).2
  have j:= (pay_at v (inverse_at_pole n)).div k (neg_ne_zero.mpr nt)
  have l : zM/z^2=pay z (P.i e) (P.i γ) (P.i T) (P.i S) (P.i h) w/b := by
    field_simp [v.nb,v.data.nz]
    linear_combination v.level
  rw [l]
  convert j using 1
  field_simp
  ring

end
end Three.TurnSimple
