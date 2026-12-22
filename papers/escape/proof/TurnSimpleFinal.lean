import TurnSimpleHeight

/-! Both axes give a simple pole with zero constant part and zero first logarithmic correction. -/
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


theorem principal (p : Value P pt (-1)) :
    Value P ((pt+1)/z) 0 ∧
    ∃ c, c≠0 ∧ Value P (z*w) c ∧ Value P (w-P.i c/z) 0 := by
  have f : Value P (zM/z^2) γ := by
    rcases v.axis with ⟨n,_⟩|⟨t,_⟩
    · exact base v p n
    · exact height v p t
  exact ⟨first v p f,integrate v p f⟩

end
end Three.TurnSimple
