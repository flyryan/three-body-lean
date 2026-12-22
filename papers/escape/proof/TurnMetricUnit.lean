import TurnSizeFinal

/-! At the shape origin a vanishing kinetic factor forces a unit inverse size. -/
namespace Three.TurnMetric
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial LineAdjoin
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {β : E} {q : ℚ}


theorem unit (u : Data P (logD D R) R) (n : w≠0) (g : γ-1≠0)
    (m : metric (P.i γ) R (sizeRate D R w)=0) :
    ∃ a : K, a≠0 ∧ Value P w a := by
  obtain ⟨q,v⟩:=u.value n
  have c:=u.vanish.pow 2
  have gap : Value P (N R) (-1):=by simpa [N] using c.sub P.one
  have two : Value P 2 (2:K) := by simpa using P.nat 2
  have k:=(((((c.add ((P.const γ).sub P.one)).mul gap).mul
    (v.pow 2)).sub (((two.mul c).mul gap).mul v))).add (u.vanish.pow 4)
  have p : Value P (metric (P.i γ) R (sizeRate D R w)) (-(γ-1)*(q:K)^2):=by
    simpa [metric,sizeRate,ratio,logD] using k
  rw [m] at p
  have b : (q:K)=0:=by
    have d:= (mul_eq_zero.mp (p.unique P.zero)).resolve_left (neg_ne_zero.mpr g)
    exact sq_eq_zero_iff.mp d
  have e : q=0:=by exact_mod_cast b
  obtain ⟨a,h⟩:=u.full w (u.no_pole v (by simp [e]))
  refine ⟨a,?_,h⟩
  rintro rfl
  obtain ⟨r,k₁,v₁⟩:=u.positive h n
  have t : q=r:=by exact_mod_cast v.unique v₁
  exact k₁.ne (e.symm.trans t)

end
end Three.TurnMetric
