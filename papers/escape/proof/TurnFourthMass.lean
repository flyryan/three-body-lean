import TurnFourthScale

/-! The first variation of the kinetic coefficient at an order-four pole. -/
namespace Three.TurnFourth
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
  {W : E} {i j l : K}
open TurnBack TurnLimit TurnHigh TurnLeading TurnFlat
variable (v : Remote P H z w b e γ T S h)
local notation "pt" => ratio H w
local notation "iv" => (z^4*w)⁻¹
local notation "bt" => b/z^4
local notation "mc" => mass z (P.i γ) (ratio H w)
include v


omit [CharZero K] [CharZero E] in
theorem kinetic (p : Value P pt (-4)) (o : Value P (z^2/W) 0)
    (y : Value P ((pt+4)/W) j) : Value P ((mc-9)/W) (-6*j) := by
  have two : Value P 2 (2:K):=by simpa using P.nat 2
  have k:=(y.mul (p.sub two)).add (o.mul
    ((((P.const γ).mul (band_at v)).mul (p.pow 2)).sub
      (p.mul ((((band_at v).mul p).add p).add two))))
  convert k using 1
  · simp only [div_mul_eq_mul_div,←add_div]
    rw [mass,band]
    ring
  · ring

omit [CharZero K] [CharZero E] in
theorem weighted (u : Value P iv a) (o : Value P (z^2/W) 0) :
    Value P ((TurnHigh.source z (P.i e) (P.i γ) (P.i S) (P.i h) iv+P.i S)/W) 0 := by
  have k:=v.data.vanish
  have two : Value P 2 (2:K):=by simpa using P.nat 2
  have f:=o.mul (((two.mul (P.const γ)).mul ((((P.const h).mul (k.pow 4)).mul
    (u.pow 2)).add ((P.one.add ((P.const e).mul k)).mul u))).sub
    ((P.const S).div (band_at v) one_ne_zero))
  rw [zero_mul] at f
  convert f using 1
  rw [TurnHigh.source,div_mul_eq_mul_div]
  congr 1
  field_simp [v.nn,v.nw,v.data.nz]
  rw [band]
  ring

end
end Three.TurnFourth
