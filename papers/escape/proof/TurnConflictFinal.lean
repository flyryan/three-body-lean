import TurnConflictAltitude

/-! Neither possible rotating axis can support all the trace constraints. -/
namespace Three.TurnConflict
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial TurnRoots TurnFifth TurnTotal TurnCount
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {k : ℝ →+* K} {α : ℝ} {A I J M : ℕ}
open scoped Classical


theorem impossible (s : Counts k α γ T S u A I J M) : False := by
  rcases s.axis with ⟨n,rfl⟩|⟨rfl,n⟩
  · exact rotating_base s n
  · exact rotating_altitude s n

end
end Three.TurnConflict
