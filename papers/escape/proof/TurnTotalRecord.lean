import TurnSumFinal

/-! The three counts and compatible sums at infinity. -/
namespace Three.TurnTotal
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial TurnSum TurnEnd TurnFlat
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {A B C : ℕ}


def amount (K : Type*) [Field K] (B C : ℕ) : K := (B:K)+4*↑C

structure Table (P : LineValue.Point K E) (H : E → E) (z : E)
    (F : Finset E) (T : K) (A B C : ℕ) (u : K) : Prop where
  card : F.card=A+B+C
  units : T=0 → A=0
  large : T≠0 → C=0
  rate : Rate P z (logs H F) (amount K B C)
  value : C=0 → Value P (total F-P.i u/z) (↑A/T)
  flat : C=0 → B=0 → Flat P z (total F) (↑A/T)

omit [CharZero K] [CharZero E] in
theorem add (f : Rate P z x a) (g : Rate P z y b) : Rate P z (x+y) (a+b) := by
  unfold Rate at *
  rw [map_add]
  convert f.add g using 1 <;> ring

omit [CharZero K] [CharZero E] in
theorem initial : Table P H z ∅ T 0 0 0 0 := by
  refine ⟨by simp,fun _=>rfl,fun _=>rfl,?_,?_,?_⟩
  · simpa [Rate,logs,amount] using P.zero
  · intro _
    simpa [total] using P.zero
  · intro _ _
    simpa [total] using Flat.const P z 0

end
end Three.TurnTotal
