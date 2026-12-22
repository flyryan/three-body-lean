import BoundaryRootExtract

/-! One polynomial vanishes at every one-sided exposed limit after specialization. -/
namespace Three.BoundaryRoot
noncomputable section
open MvPolynomial Filter Topology Set SampleCritical SampleSwap SamplePoint BoundaryFocus
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]


theorem exposed_roots [Nontrivial R] (f z : MvPolynomial ι R) :
    ∃ q : Polynomial R,q≠0 ∧ ∀ (φ : R →+* ℝ) (y : ℝ),
      exposed (values φ f z) y → read φ y q=0 := by
  obtain ⟨p,hp,g⟩:=BoundaryFocus.select f z
  obtain ⟨q,hq,w⟩:=drop hp
  exact ⟨q,hq,fun φ y h=>w φ y ((many h).mono fun c k=>g φ y c h.1 k)⟩

end
end Three.BoundaryRoot
