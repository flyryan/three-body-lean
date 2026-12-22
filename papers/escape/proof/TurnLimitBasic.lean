import TurnBackFinal

/-! Values of the regular coefficients in the reciprocal chart. -/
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


omit [CharZero K] [CharZero E] in
theorem band_at : Value P (band z) 1 := by
  simpa [band] using P.one.sub (v.data.vanish.pow 2)

omit [CharZero K] [CharZero E] in
theorem grav_at : Value P (grav z) 1 := by
  simpa [grav] using P.one.sub ((P.nat 8).mul (v.data.vanish.pow 3))

omit [CharZero K] [CharZero E] in
theorem spin_at : Value P (spinBack z (P.i T) (P.i S)) T := by
  simpa [spinBack] using (P.const T).sub
    (((P.const S).mul (v.data.vanish.pow 4)).div ((band_at v).pow 2) (by norm_num))

omit [CharZero K] in
theorem row_at (p : Value P pt r) : Value P (row H z pt) (r^2+r) := by
  simpa [row] using ((band_at v).mul
    (((v.data.quiet.small _ p.reg).add (p.pow 2)).add p)).sub ((v.data.vanish.pow 2).mul p)

omit [CharZero K] [CharZero E] in
theorem mass_at (p : Value P pt r) : Value P (mass z (P.i γ) pt) ((r+1)^2) := by
  simpa [mass] using ((((band_at v).mul p).add P.one).pow 2).add
    ((((P.const γ).mul (v.data.vanish.pow 2)).mul (band_at v)).mul (p.pow 2))

end
end Three.TurnLimit
