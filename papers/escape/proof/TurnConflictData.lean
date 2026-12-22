import TurnTraceFinal

/-! All numerical constraints imposed by the two rational sums. -/
namespace Three.TurnConflict
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial TurnRoots TurnFifth TurnTotal TurnCount
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {k : ℝ →+* K} {α : ℝ} {A I J M : ℕ}
open scoped Classical


structure Counts (k : ℝ →+* K) (α : ℝ) (γ T S u : K) (A I J M : ℕ) : Prop where
  axis : TurnAway.Axis T S
  mass : k α*(γ-1)=8
  pos : 0<α
  card : A+1=I+J+M
  units : T=0 → I=0
  large : T≠0 → M=0
  order : (A:ℝ)*(α/8)+2*bend α T= -amount ℝ J M
  pair : M=0 → u+TurnStart.slope T S=(I:K)/T ∧ k α/16*u+fifth_term γ T S=0
  simple : M=0 → J=0 → TurnStart.coeff γ T S=0

omit [CharZero K] [CharZero E] in
theorem balance (n : A+1=I+J+0) (l : 0<α)
    (r : (A:ℝ)*(α/8)+2*(-(α+8)/36)= -amount ℝ J 0)
    (t : α/16*((I:ℝ)-1)-(α+8)/36=0) : J=0 := by
  have h : (A:ℝ)+1=I+J+0:=by exact_mod_cast n
  simp only [amount,Nat.cast_zero,mul_zero,add_zero] at r
  have z : (J:ℝ)*(α+8)=0:=by linear_combination 8*r-16*t-α*h
  exact_mod_cast (mul_eq_zero.mp z).resolve_right (by positivity)

end
end Three.TurnConflict
