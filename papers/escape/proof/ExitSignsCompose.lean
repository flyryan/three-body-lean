import ExitSignsSimple

/-! Arrange a flip of one square root which leaves another one fixed. -/
namespace Three.ExitSigns
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitFlip ExitForce
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x y z r u v w : E} {D H : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {P : LineValue.Point K E} {a b c d e f g h : K}


variable {R : Type} [Field R] [Algebra R E]

omit [CharZero E] in
lemma keep (good : (E ≃ₐ[R] E) → Prop)
    (comp : ∀ σ τ,good σ → good τ → good (σ.trans τ))
    (n : x≠0) (p : ∀ σ : E ≃ₐ[R] E,σ x=x ∨ σ x= -x)
    (one : ∃ σ : E ≃ₐ[R] E,good σ ∧ σ r= -r)
    (two : ∃ σ : E ≃ₐ[R] E,good σ ∧ σ (r/x)= -(r/x)) :
    ∃ σ : E ≃ₐ[R] E,good σ ∧ σ r= -r ∧ σ x=x := by
  obtain ⟨σ,s,w⟩:=one
  rcases p σ with q|q
  · exact ⟨_,s,w,q⟩
  obtain ⟨τ,t,z⟩:=two
  rw [map_div₀,←neg_div] at z
  rcases p τ with e|e
  · rw [e,div_left_inj₀ n] at z
    exact ⟨_,t,z,e⟩
  rw [e,div_neg_eq_neg_div,←neg_div,div_left_inj₀ n,neg_inj] at z
  refine ⟨_,comp _ _ s t,?_,?_⟩
  · simp only [AlgEquiv.trans_apply,w,map_neg,z]
  · simp only [AlgEquiv.trans_apply,q,map_neg,e,neg_neg]

omit [CharZero E] in
lemma keep_one (n : x≠0) (p : ∀ σ : E ≃ₐ[R] E,σ x=x ∨ σ x= -x)
    (one : ∃ σ : E ≃ₐ[R] E,σ r= -r) (two : ∃ σ : E ≃ₐ[R] E,σ (r/x)= -(r/x)) :
    ∃ σ : E ≃ₐ[R] E,σ r= -r ∧ σ x=x := by
  simpa using keep (fun _=>True) (fun _ _ _ _=>trivial) n p
    (show ∃ σ : E ≃ₐ[R] E,True ∧ σ r= -r by simpa using one)
    (show ∃ σ : E ≃ₐ[R] E,True ∧ σ (r/x)= -(r/x) by simpa using two)

end
end Three.ExitSigns
