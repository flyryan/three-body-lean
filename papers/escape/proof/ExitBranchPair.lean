import ExitBranchOne

/-! Realize the same chosen sign on two lengths, allowing coincident factors. -/
namespace Three.ExitBranch
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitFlip ExitForce ExitSigns
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x y z r u v w : E} {D H : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {P : LineValue.Point K E} {a b c d e f g h : K} {R : Type} [Field R] [Algebra R E]


variable [FiniteDimensional R E] [IsGalois R E]

omit [CharZero E] in
lemma one (base : Base R j) (m : Param P.i s j)
    (n : s≠0) (p : Full P) (v : Value P s⁻¹ 0)
    (q : x^2=normSq s (P.i c) (P.i d)) (t : ExitSigns.single c d a b a b)
    (l : h^2=1) : ∃ σ : E ≃ₐ[R] E, Value P (σ x/s) h := by
  rcases choose n p v q l with u|u
  · exact ⟨AlgEquiv.refl,u⟩
  obtain ⟨σ,w⟩:=ExitFlip.change base (lone m t q) (q.symm ▸ basic m c d)
  exact ⟨σ,by rw [w];exact u⟩

omit [CharZero E] in
lemma pair (base : Base R j) (m : Param P.i s j)
    (n : s≠0) (p : Full P) (v : Value P s⁻¹ 0)
    (u : x^2=normSq s (P.i c) (P.i d)) (w : y^2=normSq s (P.i e) (P.i f))
    (t : ExitSigns.single c d a b a b) (z : y=x ∨ ExitSigns.single e f c d c d)
    (nx : x≠0) (l : h^2=1) :
    ∃ σ : E ≃ₐ[R] E, Value P (σ x/s) h ∧ Value P (σ y/s) h := by
  obtain ⟨σ,q⟩:=one base m n p v u t l
  rcases z with rfl|r₀
  · exact ⟨σ,q,q⟩
  obtain ⟨ρ,j₀,d₀,_⟩:=assign base m n p v w l
    (ExitSigns.independent base m r₀ w u u nx nx) σ
  exact ⟨ρ,d₀.symm ▸ q,j₀⟩

end
end Three.ExitBranch
