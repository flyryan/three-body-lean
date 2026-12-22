import TurnSumCount

/-! Adding a branch with no pole to the finite sum. -/
namespace Three.TurnSum
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial TurnLocal
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {A B C I J M : ℕ} {p p' k k' : K}


variable [DecidableEq E] (der : Law H) (n : w∉F) (t : Origin P H z F e γ T S A B C u)
include der n t

omit [CharZero K] [CharZero E] in
theorem ordinary (r : Record P H z w 0 (e/8) 0 0 a (e/16*a)) :
    Origin P H z (insert w F) e γ T S (A+1) B C (a+u) := by
  refine ⟨by rw [Finset.card_insert_of_notMem n,t.card];omega,?_,?_,t.few,?_⟩
  · rw [show logs H (insert w F)=ratio H w+logs H F by simp [logs,n]]
    convert log_add der r.log t.log using 1 <;> simp [second]
    ring
  · rw [show total (insert w F)=w+total F by simp [total,n]]
    convert fifth_add r.fifth t.fifth using 1 <;> ring
  · rcases t.pole with h|⟨x,j,g⟩
    · exact .inl h
    · exact .inr ⟨x,Finset.mem_insert_of_mem j,g⟩

omit [CharZero K] [CharZero E] in
theorem vanishing (r : Record P H z w 5 (TurnFive.byy e) 0 0 0 0) :
    Origin P H z (insert w F) e γ T S A (B+1) C u := by
  refine ⟨by rw [Finset.card_insert_of_notMem n,t.card];omega,?_,?_,t.few,?_⟩
  · rw [show logs H (insert w F)=ratio H w+logs H F by simp [logs,n]]
    convert log_add der r.log t.log using 1 <;> simp only [residue,second,Nat.cast_add,Nat.cast_one] <;> ring
  · rw [show total (insert w F)=w+total F by simp [total,n]]
    convert fifth_add r.fifth t.fifth using 1 <;> ring
  · rcases t.pole with h|⟨x,j,g⟩
    · exact .inl h
    · exact .inr ⟨x,Finset.mem_insert_of_mem j,g⟩

end
end Three.TurnSum
