import ExitFlipReal

/-! A sign can be reversed relative to the distinguished distance. -/
namespace Three.ExitFlip
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x y z r u v w : E} {D H : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {P : LineValue.Point K E} {a b c d e f g h : K}


variable {R : Type} [Field R] [Algebra R E]

omit [CharZero K] [CharZero E] in
lemma change [FiniteDimensional R E] [IsGalois R E]
    (f : Base R j) (l : x ∉ j.fieldRange) (h : x^2∈j.fieldRange) :
    ∃ σ : E ≃ₐ[R] E, σ x= -x := by
  by_contra! v
  apply l
  apply (f _).mpr
  rw [IsGalois.mem_range_algebraMap_iff_fixed]
  intro σ
  have q:=f.fixed σ h
  rw [map_pow] at q
  exact (eq_or_eq_neg_of_sq_eq_sq _ _ q).resolve_right (v σ)

omit [CharZero E] in
theorem flip [FiniteDimensional R E] [IsGalois R E] (base : Base R j)
    (m : Param i s j) (u : SplitPair a b c d)
    (q : r^2=normSq s (i a) (i b)) (g : x^2=normSq s (i c) (i d))
    (n : x≠0) :
    ∃ σ : E ≃ₐ[R] E, σ (r/x)= -(r/x) := by
  apply change base (irrational m u q g n)
  rw [div_pow,q,g]
  exact j.fieldRange.div_mem (basic m a b) (basic m c d)

end
end Three.ExitFlip
