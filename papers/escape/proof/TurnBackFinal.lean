import TurnBackEnergy

/-! Transfer the finite shape system to the algebraic place at infinity. -/
namespace Three.TurnBack
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open LineBranch


omit [CharZero K] in
theorem chart (u : Data P (logD (reverseD D R) R⁻¹) R⁻¹)
    (s : TurnShape.System D R w b (P.i e) (P.i γ) (P.i T) (P.i S) (P.i h))
    (axis : TurnAway.Axis T S) (ng : γ≠0) (ne : e+80≠0) :
    Remote P (logD (reverseD D R) R⁻¹) R⁻¹ w (R⁻¹^2*b) e γ T S h := by
  exact ⟨u,s.nw,mul_ne_zero (pow_ne_zero 2 u.nz) s.nb,
    by rw [norm s.nr];exact div_ne_zero s.nn (pow_ne_zero 2 s.nr),
    axis,ng,ne,speed s,radial s,energy s⟩

end
end Three.TurnBack
