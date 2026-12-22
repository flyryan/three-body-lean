import ExitForceProject

/-! Signed terms under the simultaneous action on the three roots. -/
namespace Three.ExitForce
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitFlip
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x y z r u v w : E} {D H : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {P : LineValue.Point K E} {a b c d e f g h : K} {R : Type} [Field R] [Algebra R E]


def axis (s c d : E) := s*(c*s+d)

omit [CharZero K] [CharZero E] in
lemma axis_mem (m : Param i s j) (c d : K) : axis s (i c) (i d)∈j.fieldRange := by
  have t : s ∈ j.fieldRange := ⟨_,m.var⟩
  exact j.fieldRange.mul_mem t (j.fieldRange.add_mem
    (j.fieldRange.mul_mem ⟨_,m.base c⟩ t) ⟨_,m.base d⟩)

variable [FiniteDimensional R E] [IsGalois R E]

omit [CharZero E] in
lemma swap (base : Base R j) (m : Param i s j) (u : SplitPair a b c d)
    (q : r^2=normSq s (i a) (i b)) (g : x^2=normSq s (i c) (i d))
    (n : x≠0) (l : w∈j.fieldRange) :
    ∃ σ : E ≃ₐ[R] E, σ ((r/x)^3*w)= -((r/x)^3*w) := by
  obtain ⟨σ,e⟩:=flip base m u q g n
  refine ⟨σ,?_⟩
  rw [map_mul,map_pow,e,base.fixed _ l]
  ring

omit [CharZero E] [CharZero K] [FiniteDimensional R E] [IsGalois R E] in
lemma possible (base : Base R j) (m : Param i s j)
    (q : r^2=normSq s (i a) (i b)) (g : x^2=normSq s (i c) (i d))
    (l : w∈j.fieldRange) (σ : E ≃ₐ[R] E) :
    σ ((r/x)^3*w)=(r/x)^3*w ∨ σ ((r/x)^3*w)= -((r/x)^3*w) := by
  have v : (r/x)^2∈j.fieldRange:=by
    rw [div_pow,q,g]
    exact j.fieldRange.div_mem (basic m a b) (basic m c d)
  have t:=base.fixed σ v
  rw [map_pow] at t
  rw [map_mul,map_pow,base.fixed _ l]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ t with z|z
  · exact Or.inl (by rw [z])
  right
  rw [z]
  ring

end
end Three.ExitForce
