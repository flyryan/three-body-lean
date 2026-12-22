import TurnSimpleSquare

/-! Recovering the finite nonzero coefficient and the missing constant term. -/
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


theorem leading (p : Value P pt (-1)) : ∃ c, Value P (z*w) c ∧ c≠0 := by
  have u : Value P (ratio H (z*w)) ((0:ℚ):K) := by
    rw [LinePole.product v.data.law v.data.nz v.nw]
    simpa using (uniform v.data).add p
  exact invertible v.data u (mul_ne_zero v.data.nz v.nw) rfl

theorem integrate (p : Value P pt (-1)) (f : Value P (zM/z^2) γ) :
    ∃ c, c≠0 ∧ Value P (z*w) c ∧ Value P (w-P.i c/z) 0 := by
  obtain ⟨c,l,n⟩:=leading v p
  have t : Value P (H (z*w)/z^1) 0 := by
    have d:= (first v p f).mul l
    rw [zero_mul] at d
    convert d using 1
    rw [prodD v.data.law,v.data.hz,ratio]
    field_simp [v.data.nz,v.nw]
    ring
  have k:=TurnMild.integrate v.data (by decide) l t
  refine ⟨c,n,l,?_⟩
  rw [pow_one,sub_div,mul_div_cancel_left₀ _ v.data.nz,zero_div] at k
  exact k

end
end Three.TurnSimple
