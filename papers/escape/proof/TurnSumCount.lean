import TurnSumLinear

/-! Branch counts and two additive measurements at the finite origin. -/
namespace Three.TurnSum
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial TurnLocal
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {A B C I J M : ℕ} {p p' k k' : K}


def residue (K : Type*) [Field K] (A B : ℕ) : K := 5*↑A-3*↑B

def second (e γ T S : K) (A B C : ℕ) : K :=
  ↑A*(e/8)+↑B*TurnFive.byy e+↑C*TurnOdd.p2 γ T S

structure Origin (P : LineValue.Point K E) (H : E → E) (z : E)
    (F : Finset E) (e γ T S : K) (A B C : ℕ) (u : K) : Prop where
  card : F.card=A+B+C
  log : Log P H z (logs H F) (residue K B C) (second e γ T S A B C)
  fifth : Fifth P z (total F) (↑C*TurnRoots.polar T S) (↑C*TurnStart.coeff γ T S)
    (u+↑C*TurnStart.slope T S) (e/16*u+↑C*TurnFifth.fifth_term γ T S)
  few : C≤1
  pole : C=0 ∨ ∃ w∈F, w∉P.S

omit [CharZero K] [CharZero E] in
theorem empty (g : Law H) :
    Origin P H z ∅ e γ T S 0 0 0 0 := by
  refine ⟨by simp,?_,?_,by decide,.inl rfl⟩
  · simpa [residue,second,logs] using log_zero P z g
  · simpa [total] using fifth_zero P z

end
end Three.TurnSum
