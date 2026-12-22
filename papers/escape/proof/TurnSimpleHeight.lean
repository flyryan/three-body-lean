import TurnSimpleBase

/-! Multiplication by the inverse size keeps energy regular when only the altitude rotates. -/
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


theorem height (p : Value P pt (-1)) (t : T=0) :
    Value P (zM/z^2) γ := by
  subst T
  obtain ⟨c,l,_⟩:=leading v p
  have z₀:=v.data.vanish
  have k : Value P (z^4*w) 0 := by
    convert (z₀.pow 3).mul l using 1 <;> ring
  have s:=TurnProduct.options v (q:= -1) (by simpa using p) (TurnProduct.height v rfl k)
  have d:=(s.resolve_right (by norm_num)).2
  have n := inverse_at_pole (singular v p)
  have two : Value P 2 (2:K):=by simpa using P.nat 2
  have y : Value P (pay z (P.i e) (P.i γ) (P.i 0) (P.i S) (P.i h) w*w) (2*γ) := by
    have g:=((two.mul (P.const γ)).mul (((P.const h).mul n).add
      (P.one.add ((P.const e).mul z₀)))).sub
      (((P.const S).mul (z₀.mul l)).div (band_at v) one_ne_zero)
    convert g using 1
    · rw [pay,map_zero]
      field_simp [v.nw,v.nn]
      ring
    · ring
  have u:= y.div d (by norm_num)
  have j : zM/z^2=pay z (P.i e) (P.i γ) (P.i 0) (P.i S) (P.i h) w*w/(b*w) := by
    rw [mul_div_mul_right _ _ v.nw]
    field_simp [v.nb,v.data.nz]
    linear_combination v.level
  rw [j]
  convert u using 1
  ring

end
end Three.TurnSimple
