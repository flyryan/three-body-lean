import BoundaryAllDistance

/-! A parameter polynomial for every boundary point of the closed range. -/
namespace Three.BoundaryAll
noncomputable section
open MvPolynomial Filter Topology Set SampleCritical SampleSwap SamplePoint BoundaryFocus BoundaryRoot
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]


theorem boundaries [Nontrivial R] (f z : MvPolynomial ι R) :
    ∃ q : Polynomial R,q≠0 ∧ ∀ (φ : R →+* ℝ) (y : ℝ),
      y∈closure (values φ f z) → read φ y q=0 ∨ y∈interior (closure (values φ f z)) := by
  obtain ⟨q,h,g⟩:=exposed_roots f z
  refine ⟨q,h,fun φ y e=>or_iff_not_imp_left.mpr fun v=>?_⟩
  exact inside (g:=fun w=>read φ w q) (g φ) e (SampleSwap.along φ q tendsto_id) v

lemma no_region {S : Set ℝ} {y : ℝ} (s : S.Finite) : y ∉ interior (closure S) := by
  rw [s.isClosed.closure_eq]
  intro h
  exact (infinite_of_mem_nhds y (mem_interior_iff_mem_nhds.mp h)) s

theorem finite [Nontrivial R] (f z : MvPolynomial ι R) :
    ∃ q : Polynomial R,q≠0 ∧ ∀ (φ : R →+* ℝ), (values φ f z).Finite →
      ∀ y∈values φ f z, read φ y q=0 := by
  obtain ⟨q,h,e⟩:=boundaries f z
  exact ⟨q,h,fun φ s y k=>(e φ y (subset_closure k)).resolve_right (no_region s)⟩

end
end Three.BoundaryAll
