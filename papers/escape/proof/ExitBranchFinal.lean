import ExitBranchPair

/-! Four residue tests survive even if the two nondistinguished radii coincide. -/
namespace Three.ExitBranch
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitFlip ExitForce ExitSigns
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x y z r u v w : E} {D H : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {P : LineValue.Point K E} {a b c d e f g h : K} {R : Type} [Field R] [Algebra R E]


variable [FiniteDimensional R E] [IsGalois R E]

omit [CharZero E] in
theorem four (base : Base R j) (m : Param P.i s j)
    (n : s≠0) (p : Full P) (v : Value P s⁻¹ 0)
    (q : r^2=normSq s (P.i a) (P.i b))
    (u : x^2=normSq s (P.i c) (P.i d)) (w : y^2=normSq s (P.i e) (P.i f))
    (o : ExitSigns.single a b c d e f)
    (t : ExitSigns.single c d a b a b) (z : y=x ∨ ExitSigns.single e f c d c d)
    (nx : x≠0) (ny : y≠0) (k : g^2=1) (l : h^2=1) :
    ∃ σ : E ≃ₐ[R] E, Value P (σ r/s) g ∧ Value P (σ x/s) h ∧ Value P (σ y/s) h := by
  obtain ⟨σ,α,β⟩:=pair base m n p v u w t z nx l
  obtain ⟨ρ,γ,d₀,e₀⟩:=assign base m n p v q k
    (ExitSigns.independent base m o q u w nx ny) σ
  exact ⟨ρ,γ,by rw [d₀];exact α,by rw [e₀];exact β⟩

omit [CharZero E] in
theorem real [IsAlgClosed K] (base : Base R j) (m : Param P.i s j)
    (n : s≠0) (p : Full P) (v : Value P s⁻¹ 0) (k : ℝ →+* K)
    {A B C F G L : ℝ}
    (q : r^2=normSq s (P.i (k A)) (P.i (k B)))
    (u : x^2=normSq s (P.i (k C)) (P.i (k F)))
    (w : y^2=normSq s (P.i (k G)) (P.i (k L)))
    (b : 0<B) (c : 0<F) (d : 0<L) (ac : A≠C) (ag : A≠G)
    (eq : G=C → L=F → y=x)
    (nx : x≠0) (ny : y≠0) (kg : g^2=1) (kh : h^2=1) :
    ∃ σ : E ≃ₐ[R] E, Value P (σ r/s) g ∧ Value P (σ x/s) h ∧ Value P (σ y/s) h := by
  refine four base m n p v q u w (ExitSigns.isolate k b (.inl ac) (.inl ag))
    (ExitSigns.isolate k c (.inl ac.symm) (.inl ac.symm)) ?_ nx ny kg kh
  by_cases z : y=x
  · exact .inl z
  have r₀ : G≠C ∨ L≠F := or_iff_not_imp_left.mpr (fun u₀ v₀=>z (eq (not_not.mp u₀) v₀))
  exact .inr (ExitSigns.isolate k d r₀ r₀)

end
end Three.ExitBranch
