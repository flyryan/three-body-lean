import TurnCountScalar

/-! The real sign inequalities and integer counts. -/
namespace Three.TurnCount
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial TurnFinite TurnModel TurnSum TurnTotal
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {k : ℝ →+* K} {α : ℝ} {A B C I J M : ℕ}
open scoped Classical


omit [CharZero E] in
theorem sign [IsAlgClosed K] (g : k α*(γ-1)=8) (t : TurnAway.Axis T S)
    (r : Cubes i R (model i R (residue K B C) (TurnSum.second (k α) γ T S A B C)
      (amount K J M))) :
    5*B≤3*C ∧ quadratic α T A B C= -amount ℝ J M := by
  have p : residue K B C=k (5*(B:ℝ)-3*C):=by
    simp [residue,map_ofNat]
  have h : amount K J M=k (amount ℝ J M):=by simp [amount,map_ofNat]
  rw [p,h,mapped g t] at r
  obtain ⟨u,v⟩:=TurnCube.constrain r
  exact ⟨by exact_mod_cast (sub_nonpos.mp u),v⟩

omit [CharZero K] [CharZero E] in
theorem counts (l : 0<α) (n : 0<A+B+C) (f : C≤1)
    (r : 5*B≤3*C) (p : quadratic α T A B C= -amount ℝ J M) :
    B=0 ∧ C=1 ∧ (A:ℝ)*(α/8)+2*bend α T= -amount ℝ J M := by
  have b : B=0:=by omega
  subst B
  have u : C≠0:=by
    intro z
    subst C
    have e : 0<A:=by omega
    simp [quadratic,amount] at p
    have j : 0<(A:ℝ)*(α/8):=by positivity
    linarith [Nat.cast_nonneg (α:=ℝ) J,Nat.cast_nonneg (α:=ℝ) M]
  have y : C=1:=by omega
  subst C
  exact ⟨rfl,rfl,by simpa [quadratic] using p⟩

end
end Three.TurnCount
