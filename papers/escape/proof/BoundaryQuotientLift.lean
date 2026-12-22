import RateModelFinal

/-! Specializing the coefficient ring along a ring homomorphism. -/
namespace Three.BoundaryQuotient
noncomputable section
open MvPolynomial Filter Topology Set SampleCritical SampleSwap SamplePoint BoundaryFocus BoundaryAll
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]


variable {A : Type} [CommRing A]

omit [Fintype ι] in
lemma change (j : R →+* A) (φ : A →+* ℝ) (x : ι→ℝ) (p : MvPolynomial ι R) :
    eval₂Hom φ x (MvPolynomial.map j p) = eval₂Hom (φ.comp j) x p := by
  change eval₂ _ _ _=eval₂ _ _ _
  rw [MvPolynomial.eval₂_map]

omit [Fintype ι] in
lemma same (j : R →+* A) (φ : A →+* ℝ) (f z : MvPolynomial ι R) :
    values φ (MvPolynomial.map j f) (MvPolynomial.map j z) =
    values (φ.comp j) f z := by
  unfold values
  simp only [change]

lemma read_map (j : R →+* A) (φ : A →+* ℝ) (y : ℝ) (p : Polynomial R) :
    read φ y (p.map j)=read (φ.comp j) y p := by
  change Polynomial.eval₂ _ _ _=Polynomial.eval₂ _ _ _
  rw [Polynomial.eval₂_map]

lemma coefficient {p : Polynomial R} {I : Ideal R}
    (n : p.map (Ideal.Quotient.mk I)≠0) : ∃ i,p.coeff i∉I := by
  by_contra! e
  apply n
  ext i
  rw [Polynomial.coeff_map,Polynomial.coeff_zero,Ideal.Quotient.eq_zero_iff_mem]
  exact e i

end
end Three.BoundaryQuotient
