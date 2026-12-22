import ExitSignsCompose

/-! Use the stabilizer of one root to fix two of them simultaneously. -/
namespace Three.ExitSigns
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitFlip ExitForce
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x y z r u v w : E} {D H : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {P : LineValue.Point K E} {a b c d e f g h : K}


variable {R : Type} [Field R] [Algebra R E]

omit [CharZero E] in
theorem keep_two (n : x≠0) (u : y≠0)
    (p : ∀ σ : E ≃ₐ[R] E,σ x=x ∨ σ x= -x)
    (q : ∀ σ : E ≃ₐ[R] E,σ y=y ∨ σ y= -y)
    (a : ∃ σ : E ≃ₐ[R] E,σ r= -r)
    (b : ∃ σ : E ≃ₐ[R] E,σ (r/x)= -(r/x))
    (c : ∃ σ : E ≃ₐ[R] E,σ (r/y)= -(r/y))
    (d : ∃ σ : E ≃ₐ[R] E,σ (r/(y*x))= -(r/(y*x))) :
    ∃ σ : E ≃ₐ[R] E,σ r= -r ∧ σ x=x ∧ σ y=y := by
  have w (σ τ : E ≃ₐ[R] E) (h : σ x=x) (g : τ x=x) : (σ.trans τ) x=x := by
    rw [AlgEquiv.trans_apply,h,g]
  have v (z : E) (e : ∃ σ : E ≃ₐ[R] E,σ z= -z)
      (f : ∃ σ : E ≃ₐ[R] E,σ (z/x)= -(z/x)) :
      ∃ σ : E ≃ₐ[R] E,σ x=x ∧ σ z= -z := by
    obtain ⟨σ,h,g⟩:=keep_one n p e f
    exact ⟨σ,g,h⟩
  rw [show r/(y*x)=r/y/x by ring] at d
  obtain ⟨σ,h,j,l⟩:=keep (fun σ : E ≃ₐ[R] E=>σ x=x) w u q (v r a b) (v (r/y) c d)
  exact ⟨σ,j,h,l⟩

omit [CharZero E] [CharZero K] in
lemma signed (base : Base R j) (p : x^2∈j.fieldRange) (σ : E ≃ₐ[R] E) :
    σ x=x ∨ σ x= -x := by
  have z:=base.fixed σ p
  rw [map_pow] at z
  exact eq_or_eq_neg_of_sq_eq_sq _ _ z

end
end Three.ExitSigns
