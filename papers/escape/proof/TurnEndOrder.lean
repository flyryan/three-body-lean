import TurnRejectFinal

/-! The list of possible logarithmic orders at infinity. -/
namespace Three.TurnEnd
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnBack TurnLimit TurnFlat
variable (v : Remote P H z w b e γ T S h)
local notation "pt" => ratio H w
include v


theorem options (n : w∉P.S) (p : Value P pt (q:K)) :
    q= -1 ∨ (q= -4 ∧ T=0) := by
  rcases v.axis with ⟨g,_⟩|⟨t,_⟩
  · exact .inl (pole v p n g).1
  by_cases l : q≤ -4
  · exact .inr ⟨(TurnHigh.high v t p l).1,t⟩
  have k : Value P (ratio H (z^4*w)) (((4+q):ℚ):K):=by
    rw [LinePole.product v.data.law (pow_ne_zero _ v.data.nz) v.nw]
    push_cast
    simpa using (TurnLeading.powers v.data 4).rate.add p
  obtain ⟨a,f⟩:=v.data.full _ (v.data.no_pole k (by linarith))
  have u : a=0:=by
    rcases fork v.data (mul_ne_zero (pow_ne_zero 4 v.data.nz) v.nw) k f with x|x
    · linarith [x.1]
    · exact x.2
  subst a
  rcases TurnProduct.options v p (TurnProduct.height v t f) with x|x
  · exact .inl x.1
  linarith [negative v.data p n,x.1]

end
end Three.TurnEnd
