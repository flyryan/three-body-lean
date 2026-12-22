import BoundaryQuotientLift

/-! The exceptional coefficient can be chosen outside any prescribed proper ideal. -/
namespace Three.BoundaryQuotient
noncomputable section
open MvPolynomial Filter Topology Set SampleCritical SampleSwap SamplePoint BoundaryFocus BoundaryAll
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]


theorem relative (I : Ideal R) (n : I≠⊤) (f z : MvPolynomial ι R) :
    ∃ p : Polynomial R,(∃ i,p.coeff i∉I) ∧ ∀ (φ : R →+* ℝ),I≤RingHom.ker φ →
    ∀ y∈closure (values φ f z),read φ y p=0 ∨ y∈interior (closure (values φ f z)) := by
  let j := Ideal.Quotient.mk I
  let _ := Ideal.Quotient.nontrivial_iff.mpr n
  obtain ⟨q,u,b⟩:=boundaries (MvPolynomial.map j f) (MvPolynomial.map j z)
  obtain ⟨p,rfl⟩:=Polynomial.map_surjective j Ideal.Quotient.mk_surjective q
  refine ⟨p,coefficient u,?_⟩
  intro φ k
  let ψ := Ideal.Quotient.lift I φ (fun _ e=>k e)
  have e : ψ.comp j=φ := by
    apply RingHom.ext
    intro a
    rfl
  have g := b ψ
  simp only [same,read_map,e] at g
  exact g

theorem finite (I : Ideal R) (n : I≠⊤) (f z : MvPolynomial ι R) :
    ∃ p : Polynomial R,(∃ i,p.coeff i∉I) ∧ ∀ (φ : R →+* ℝ),I≤RingHom.ker φ →
      (values φ f z).Finite → ∀ y∈values φ f z,read φ y p=0 := by
  obtain ⟨p,j,b⟩:=relative I n f z
  exact ⟨p,j,fun φ k h y v=>(b φ k _ (subset_closure v)).resolve_right (no_region h)⟩

end
end Three.BoundaryQuotient
