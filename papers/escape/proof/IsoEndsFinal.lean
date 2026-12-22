import IsoEndsZero

/-! The residue data needed in the global mean. A rational flag records the smaller root. -/
namespace Three.IsoEnds
noncomputable section
open LogPole LinePole LineValue LineTame IsoIndicial IsoTaylor IsoRead
variable {K E : Type*} [Field K] [Field E] {P : LineValue.Point K E}
  {H : E → E} {z L : E} {e l X Y : K}


variable [CharZero K] [CharZero E]

theorem at_zero (u : Data P H z) (s : SmallEnd P H z L e) :
    ∃ (l X : K) (f : ℚ), 0≤f ∧ f≤1 ∧ Value P L l ∧ Value P ((L-P.i l)/z) X ∧
      Digit P H z L 3 (1+e*X/16-20*(f:K)/9) := by
  rcases small_lead u s with b|b
  · obtain ⟨X,v,_,d⟩ := high u s b
    exact ⟨16,X,0,le_rfl,by decide,b,v,by simpa using d⟩
  obtain ⟨v,_,d⟩ := low u s b
  refine ⟨8/3,0,1,by decide,le_rfl,b,v,?_⟩
  convert d using 1
  rw [Rat.cast_one]
  ring

end
end Three.IsoEnds
