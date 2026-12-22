import TurnTwinFinal

/-! Cubic readings with a vanishing first-order term. -/
namespace Three.TurnJet
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K} {i j l k d f : K}


structure Jet (P : LineValue.Point K E) (z x : E) (a i j : K) : Prop where
  endval : Value P ((x-P.i a-P.i i*z^2)/z^3) j

namespace Jet

omit [CharZero K] [CharZero E] in
lemma low (t : Jet P z x a i j) (u : Data P H z) : Value P ((x-P.i a)/z^2) i := by
  have r:= (u.vanish.mul t.endval).add (P.const i)
  rw [zero_mul,zero_add] at r
  convert r using 1
  field_simp [u.nz]
  ring

omit [CharZero K] [CharZero E] in
lemma base (t : Jet P z x a i j) (u : Data P H z) : Value P x a := by
  have k:=((u.vanish.pow 2).mul (t.low u)).add (P.const a)
  simpa [mul_div_cancel₀ _ (pow_ne_zero 2 u.nz)] using k

omit [CharZero K] [CharZero E] in
lemma const (P : LineValue.Point K E) (z : E) (a : K) :
    Jet P z (P.i a) a 0 0 :=
  ⟨by simpa using P.zero⟩

omit [CharZero K] [CharZero E] in
lemma sq (P : LineValue.Point K E) (z : E) : Jet P z (z^2) 0 1 0 :=
  ⟨by simpa using P.zero⟩

omit [CharZero K] [CharZero E] in
lemma cube (u : Data P H z) : Jet P z (z^3) 0 0 1 :=
  ⟨by simpa using TurnLeading.self (pow_ne_zero 3 u.nz) P⟩

end Jet

end
end Three.TurnJet
