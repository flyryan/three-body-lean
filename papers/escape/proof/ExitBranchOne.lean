import ExitSignsFinal

/-! Set the leading sign of one normalized radius at an infinite place. -/
namespace Three.ExitBranch
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitFlip ExitForce ExitSigns
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x y z r u v w : E} {D H : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {P : LineValue.Point K E} {a b c d e f g h : K} {R : Type} [Field R] [Algebra R E]


omit [CharZero K] [CharZero E] in
lemma choose (n : s≠0) (p : Full P) (v : Value P s⁻¹ 0)
    (q : r^2=normSq s (P.i a) (P.i b)) (d : c^2=1) :
    Value P (r/s) c ∨ Value P (-r/s) c := by
  have z:=at_infinity n v q
  obtain ⟨h,t⟩:=p _ (of_square z.reg)
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (((t.pow 2).unique z).trans d.symm) with l|l
  · exact Or.inl (l ▸ t)
  right
  rw [neg_div]
  simpa only [l,neg_neg] using t.neg

omit [CharZero K] [CharZero E] in
lemma assign (base : Base R j) (m : Param P.i s j)
    (n : s≠0) (p : Full P) (v : Value P s⁻¹ 0)
    (q : r^2=normSq s (P.i a) (P.i b)) (d : c^2=1)
    (a₀ : ∃ τ : E ≃ₐ[R] E,τ r= -r ∧ τ x=x ∧ τ y=y)
    (σ : E ≃ₐ[R] E) :
    ∃ ρ : E ≃ₐ[R] E, Value P (ρ r/s) c ∧ ρ x=σ x ∧ ρ y=σ y := by
  have k:=base.fixed σ (show r^2∈j.fieldRange from q.symm ▸ basic m a b)
  rw [map_pow,q] at k
  rcases choose n p v k d with g|g
  · exact ⟨σ,g,rfl,rfl⟩
  obtain ⟨τ,u,l,w⟩:=a₀
  refine ⟨τ.trans σ,?_,?_,?_⟩
  · simpa only [AlgEquiv.trans_apply,u,map_neg] using g
  · rw [AlgEquiv.trans_apply,l]
  · rw [AlgEquiv.trans_apply,w]

end
end Three.ExitBranch
