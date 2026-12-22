import SampleFiniteBox

/-! A monic relation for any readout holds on every real solution at every specialization. -/
namespace Three.SampleFinite
noncomputable section
open MvPolynomial
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ι : Type} [Fintype ι]
    {D : ℕ} {b : ι → MvPolynomial ι R} {F : MvPolynomial ι R →ₐ[R] A}


/-- The polynomial depends only on the input equations and the readout. -/
theorem eliminate (k : ∀ i,(b i).totalDegree<D) (z : MvPolynomial ι R) :
    ∃ q : Polynomial R, q.Monic ∧
    ∀ (φ : R →+* ℝ) (x : ι → ℝ),
      (∀ i, x i ^ D = eval₂Hom φ x (b i)) →
      q.eval₂ φ (eval₂Hom φ x z) = 0 := by
  let J := Set.range fun i => (X i ^ D : MvPolynomial ι R) - b i
  let I := Ideal.span J
  let π := Ideal.Quotient.mkₐ R I
  have h : ∀ i, π (X i ^ D) = π (b i) := by
    intro i
    rw [show ⇑π=⇑(Ideal.Quotient.mk I) from Ideal.Quotient.mkₐ_eq_mk R I]
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span (s:=J) ⟨i,rfl⟩)
  let := finite k h (Ideal.Quotient.mkₐ_surjective R I)
  obtain ⟨q,g,r⟩ := IsIntegral.of_finite R (π z)
  refine ⟨q,g,?_⟩
  intro φ x t
  let e := eval₂Hom φ x
  have m : I ≤ RingHom.ker e := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply RingHom.mem_ker.mpr
    rw [map_sub,map_pow,sub_eq_zero]
    exact (congrArg (· ^ D) (show e (X i) = x i from eval₂_X _ _ _)).trans (t i)
  let f := Ideal.Quotient.lift I e fun _ a => RingHom.mem_ker.mp (m a)
  have hf : ∀ y, f (π y) = e y := fun _ => Ideal.Quotient.lift_mk _ _ _
  have ef : f.comp (algebraMap R _) = φ := by
    ext a
    change f (π (C a)) = φ a
    rw [hf,eval₂Hom_C]
  have w := congrArg f r
  rw [Polynomial.hom_eval₂,ef,hf,map_zero] at w
  exact w

end
end Three.SampleFinite
