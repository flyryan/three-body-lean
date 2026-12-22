import TurnCountBounds

/-! The three counts at zero for two rational sums. -/
namespace Three.TurnCount
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial TurnFinite TurnModel TurnSum TurnTotal
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {k : ℝ →+* K} {α : ℝ} {A B C I J M : ℕ}
open scoped Classical


theorem restrict [IsAlgClosed K] (s : Param P.i R j)
    (g : k α*(γ-1)=8) (t : TurnAway.Axis T S) (l : 0<α) (n : F.Nonempty)
    (w : logs (logD D R) F∈j.fieldRange)
    (r : Off P.i R (TurnFinite.clear R (logs (logD D R) F)))
    (f : Cubes P.i R (TurnFinite.clear R (logs (logD D R) F)))
    (z₀ : Data P (logD D R) R) (y : Origin P (logD D R) R F (k α) γ T S A B C u)
    (h : P₁.i=P.i) (q : Value P₁ R⁻¹ 0) (v₀ : Table P₁ (logD D R) R⁻¹ F T I J M v) :
    B=0 ∧ C=1 ∧ (A:ℝ)*(α/8)+2*bend α T= -amount ℝ J M := by
  rw [TurnModel.determine s w r z₀ y.log h q v₀.rate] at f
  obtain ⟨e,j⟩:=sign g t f
  exact counts l (y.card ▸ Finset.card_pos.mpr n) y.few e j

end
end Three.TurnCount
