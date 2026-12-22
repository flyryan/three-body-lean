import LineAverageCases

/-! One rational fraction controls the far residue, the next two coefficients and the exceptional mass test. -/
namespace Three.LineAverage
noncomputable section
open ZPlane LogPole LineValue LineTame LineTrial LineBalance
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {n : ℕ}
  {P : LineValue.Point K E} {H : E → E} {z x : E} {a : K}


variable {a b c : K} {F : Fin (n+1) → E}

theorem outer (d : a+c≠0) (l : Law H) (r : ∀ i, Alternatives P H z (F i) a b c) :
    ∃ (w : ℚ) (X : K), 0≤w ∧ w≤1 ∧ (0<w → (a-c)*(5*a-4*b+5*c)=0) ∧
      Reading P H z (avg F) (LineWall.cap a c (w:K)) X (term a b c (w:K) X) ∧
      (w=0 → ∀ i, Value P (F i) (2*(a+c)) ∧
        (F i-P.i (2*(a+c)))/z∈P.S ∧ H (F i)/z∈P.S) := by
  choose W X p q u t using fun i => label d (r i)
  obtain ⟨g,v⟩ := nonnegative p
  have o : avg W ≤ 1 := by
    rw [avg,div_le_iff₀ (by positivity : (0:ℚ)<n+1)]
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => q i)
    simpa using h
  refine ⟨avg W,avg X,g,o,?_,?_,?_⟩
  · intro h
    by_contra j
    have i : ∀ k, W k=0 := fun k => Classical.byContradiction fun m => j (u k m)
    have e : avg W=0 := by rw [show W=fun _ => 0 from funext i,avg_const]
    exact h.ne' e
  · have y := readings l t
    obtain ⟨j,k⟩ := weighted (a:=a) (b:=b) (c:=c) W X
    rw [j,k] at y
    exact y
  intro e i
  have y := t i
  simp only [v e i,Rat.cast_zero,LineWall.cap,mul_zero,zero_div,sub_zero] at y
  exact ⟨y.leading,y.start.reg,y.rate⟩

end
end Three.LineAverage
