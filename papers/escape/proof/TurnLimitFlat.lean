import TurnLimitFinite

/-! The regular coefficients have no first-order variation. -/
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


open TurnFlat

omit [CharZero K] [CharZero E] in
theorem band_flat : Flat P z (band z) 1 := by
  simpa [band] using (Flat.const P z 1).sub (Flat.of_jet v.data (TurnJet.Jet.sq P z))

omit [CharZero K] [CharZero E] in
theorem grav_flat : Flat P z (grav z) 1 := by
  simpa [grav,map_ofNat] using (Flat.const P z 1).sub
    ((Flat.const P z 8).mul (Flat.of_jet v.data (TurnJet.Jet.cube v.data)))

omit [CharZero K] [CharZero E] in
theorem spin_flat : Flat P z (spinBack z (P.i T) (P.i S)) T := by
  have j : Flat P z (z^4) 0 := by
    simpa [←pow_mul] using (Flat.of_jet v.data (TurnJet.Jet.sq P z)).sq
  simpa [spinBack] using (Flat.const P z T).sub (((Flat.const P z S).mul j).div
    (band_flat v).sq v.data (by norm_num))

omit [CharZero K] [CharZero E] in
theorem limit (u : Value P w⁻¹ a) (p : Value P pt r) (m : r+1≠0) :
    Flat P z b 0 := by
  have f:=Flat.small v.data ((pay_at v u).div (mass_at v p) (pow_ne_zero 2 m)).reg
  rwa [← mul_div_assoc,←v.level,mul_div_cancel_right₀ _ ((mass_at v p).ne (pow_ne_zero 2 m))] at f

end
end Three.TurnLimit
