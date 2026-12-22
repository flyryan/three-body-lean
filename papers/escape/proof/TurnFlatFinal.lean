import TurnFlatAlgebra

/-! A regularized forcing controls cubic and fifth order without a convergent series. -/
namespace Three.TurnFlat
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K} {i j l k d f : K}
open TurnDiff TurnJet


omit [CharZero K] [CharZero E] in
theorem cubic (u : Data P H z) (r : Flat P z y c) (s : x=P.i a+z^2*y+P.i j*z^3) :
    TurnJet.Jet P z x a c j := by
  constructor
  have v:=(r.first u).add (P.const j)
  rw [zero_add] at v
  convert v using 1
  rw [s]
  field_simp [u.nz]
  ring

omit [CharZero K] [CharZero E] in
theorem fifth (u : Data P H z) (r : TurnJet.Jet P z y c k l)
    (s : x=P.i a+z^2*y+P.i j*z^3) :
    Value P ((x-P.i a-P.i c*z^2-P.i j*z^3-P.i k*z^4)/z^5) l := by
  convert r.endval using 1
  rw [s]
  field_simp [u.nz]
  ring

end
end Three.TurnFlat
