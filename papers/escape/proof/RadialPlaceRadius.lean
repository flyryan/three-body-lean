import RadialPlaceValue

/-! The two possible radius values are nonzero and miss the denominators. -/
namespace Three.RadialPlace
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse RadialForm RadialExact
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {T z r x w w₁ w₂ h : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E} {k : ℝ →+* K}
  {P : LineValue.Point K E} {a b c d u v : K} {p : Expr} {A B C : K}

omit [CharZero K] [CharZero E] in
lemma obtain_value (m : Data P (logD D z) z) (q : r^2=T^2+P.i c)
    (t : Value P T u) (n : u^2+c ≠ 0) (g : c≠0) :
    ∃ v : K, Value P r v ∧ v≠0 ∧ v+u≠0 ∧ -v+u≠0 := by
  have h : Value P (r^2) (u^2+c) := by
    rw [q]
    exact (t.pow 2).add (P.const c)
  obtain ⟨v,b⟩ := m.full r (of_square h.reg)
  have k := (b.pow 2).unique h
  refine ⟨v,b,?_,?_,?_⟩
  · rintro rfl
    exact n (by rw [←k];ring)
  · intro e
    rw [eq_neg_of_add_eq_zero_left e,neg_sq] at k
    exact g (by linear_combination -k)
  intro e
  apply g
  rw [show v=u by linear_combination -e] at k
  linear_combination -k
end
end Three.RadialPlace
