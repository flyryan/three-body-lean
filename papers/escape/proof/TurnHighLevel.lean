import TurnHighChange

/-! Energy and inverse logarithmic order in the fourth-power chart. -/
namespace Three.TurnHigh
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnBack TurnLimit
variable (v : Remote P H z w b e γ T S h)
local notation "pt" => ratio H w
local notation "iv" => (z^4*w)⁻¹
local notation "bt" => b/z^4
include v


omit [CharZero K] [CharZero E] in
theorem level (t : T=0) :
    bt*mass z (P.i γ) pt=source z (P.i e) (P.i γ) (P.i S) (P.i h) iv := by
  rw [div_mul_eq_mul_div,v.level,t,pay,map_zero,source]
  field_simp [v.nn,v.nw,v.data.nz]
  ring

omit [CharZero E] in
theorem regular_order (p : Value P pt (q:K)) : Value P (ratio H iv) ((-(q+4):ℚ):K) := by
  rw [LineTame.ratio_inv v.data.law (mul_ne_zero (pow_ne_zero _ v.data.nz) v.nw),
    LinePole.product v.data.law (pow_ne_zero _ v.data.nz) v.nw]
  have u:=(TurnLeading.powers v.data 4).rate
  push_cast
  rw [add_comm (q:K)]
  simpa using (u.add p).neg

omit [CharZero K] [CharZero E] in
theorem influx_at (u : Value P iv a) :
    Value P (influx z (P.i S) iv) (a+S) := by
  simpa [influx] using ((grav_at v).mul u).add
    ((P.const S).div ((band_at v).pow 2) (by norm_num))

end
end Three.TurnHigh
