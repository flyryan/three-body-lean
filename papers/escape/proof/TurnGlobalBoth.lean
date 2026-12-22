import TurnConflictFinal

/-! Test both rational functions on one nonempty set of distinct branches. -/
namespace Three.TurnGlobal
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial TurnSum TurnTotal TurnFinite
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {k : ℝ →+* K} {α : ℝ} {A B C I J M : ℕ}
open scoped Classical


theorem both [IsAlgClosed K] (s : Param P.i R j)
    (g : k α*(γ-1)=8) (t : TurnAway.Axis T S) (l : 0<α) (n : F.Nonempty)
    (w : logs (logD D R) F∈j.fieldRange) (q : total F∈j.fieldRange)
    (o : Off P.i R (total F))
    (r : Off P.i R (TurnFinite.clear R (logs (logD D R) F)))
    (f : Cubes P.i R (TurnFinite.clear R (logs (logD D R) F)))
    (z₀ : Data P (logD D R) R) (y : Origin P (logD D R) R F (k α) γ T S A B C u)
    (h : P₁.i=P.i) (z₁ : Data P₁ (logD (reverseD D R) R⁻¹) R⁻¹)
    (b : Table P₁ (logD D R) R⁻¹ F T I J M v) : False := by
  obtain ⟨rfl,rfl,a⟩:=TurnCount.restrict s g t l n w r f z₀ y h z₁.vanish b
  have eq:=y.fifth
  simp only [Nat.cast_one,one_mul] at eq
  apply TurnConflict.impossible (k:=k) (α:=α) (γ:=γ) (T:=T) (S:=S) (u:=u)
    (A:=A) (I:=I) (J:=J) (M:=M)
  refine ⟨t,g,l,?_,b.units,b.large,a,?_,?_⟩
  · simpa only [add_zero] using y.card.symm.trans b.card
  · exact fun l₀=>TurnTrace.compare s z₀.nz z₀.vanish eq o q h z₁.vanish (b.value l₀)
  · exact fun l₀ l₁=>TurnTrace.simple s z₀.nz z₀.vanish eq o q h z₁ (b.flat l₀ l₁)

end
end Three.TurnGlobal
