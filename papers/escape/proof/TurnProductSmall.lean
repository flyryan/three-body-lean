import TurnProductChart

/-! Two vanishing products give the same leading equations. -/
namespace Three.TurnProduct
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnBack TurnLimit
variable (v : Remote P H z w b e γ T S h)
local notation "pt" => ratio H w
include v


structure Low (P : LineValue.Point K E) (z w : E) (e T S : K) : Prop where
  source : Value P (supply z (P.i T) (P.i S) w) 1
  right : Value P (lift z (P.i e) (P.i T) w) 1

omit [CharZero K] [CharZero E] in
theorem low (u : Value P (P.i T*w) 0) (j : Value P (z^4*w) 0) :
    Low P z w e T S := by
  constructor
  · have l:=(grav_at v).sub (u.sub (((P.const S).mul j).div ((band_at v).pow 2) (by norm_num)))
    rw [supply,spinBack,sub_mul,div_mul_eq_mul_div,mul_assoc]
    simpa using l
  · simpa [lift] using (P.one.add ((P.const e).mul (v.data.vanish.pow 3))).sub u

omit [CharZero K] [CharZero E] in
theorem zero (u : Value P w 0) : Low P z w e T S := by
  exact low v (by simpa using (P.const T).mul u) (by simpa using (v.data.vanish.pow 4).mul u)

omit [CharZero K] [CharZero E] in
theorem height (u : T=0) (j : Value P (z^4*w) 0) : Low P z w e T S :=
  low v (by rw [u,map_zero,zero_mul];exact P.zero) j

end
end Three.TurnProduct
