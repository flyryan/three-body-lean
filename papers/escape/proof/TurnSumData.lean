import TurnEndFinal

/-! The same finite set of distinct sizes is tested at every place. -/
namespace Three.TurnSum
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial TurnLocal
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {A B C I J M : ℕ} {p p' k k' : K}


def logs (H : E → E) (F : Finset E) := ∑ w ∈ F, ratio H w
def total (F : Finset E) := ∑ w ∈ F, w

def Solutions (i : K →+* E) (D : E → E) (R : E) (e γ T S h : K) (F : Finset E) : Prop :=
  ∀ w∈F, ∃ β, TurnShape.System D R w β (i e) (i γ) (i T) (i S) (i h)

structure Family (i : K →+* E) (D : E → E) (R : E) (e γ T S h : K) (F : Finset E) : Prop where
  solves : Solutions i D R e γ T S h F
  axis : TurnAway.Axis T S
  gap : γ-1≠0
  ng : γ≠0
  nores : e+80≠0

omit [CharZero K] [CharZero E] in
theorem single (s : Family P.i D R e γ T S h F) (g : Data P (logD D R) R) (t : w∈F) :
    ∃ β, TurnZero.Near P D R w β e γ T S h := by
  obtain ⟨β,k⟩:=s.solves _ t
  exact ⟨β,g,k,s.axis,s.gap,s.ng⟩

omit [CharZero K] [CharZero E] in
theorem shrink {G : Finset E} (s : Family i D R e γ T S h F) (r : G⊆F) :
    Family i D R e γ T S h G :=
  {s with solves:=fun w j=>s.solves w (r j)}

end
end Three.TurnSum
