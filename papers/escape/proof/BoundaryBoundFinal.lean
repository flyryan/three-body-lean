import BoundaryBoundDegree

/-! A uniform bound for the boundary of the closed range, even on exceptional coefficient strata. -/
namespace Three.BoundaryBound
noncomputable section
open MvPolynomial Filter Topology Set SampleCritical SampleSwap SamplePoint BoundaryFocus
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]


variable [IsNoetherianRing R]

theorem list (f z : MvPolynomial ι R) :
    ∃ N : ℕ, ∀ φ : R →+* ℝ, ∃ A : Finset ℝ, A.card≤N ∧
      ∀ y∈closure (values φ f z),y∈A ∨ y∈interior (closure (values φ f z)) := by
  classical
  obtain ⟨N,h⟩ := cap f z ⊥
  refine ⟨N,fun φ=>?_⟩
  obtain ⟨p,n,d,b⟩ := h φ bot_le
  refine ⟨p.roots.toFinset,(Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' p).trans d),?_⟩
  intro y k
  exact (b y k).imp_left fun e=>Multiset.mem_toFinset.mpr ((Polynomial.mem_roots n).mpr e)

theorem uniform (f z : MvPolynomial ι R) :
    ∃ N : ℕ, ∀ φ : R →+* ℝ,(values φ f z).Finite →
      ∃ A : Finset ℝ,A.card≤N ∧ values φ f z ⊆ (A : Set ℝ) := by
  obtain ⟨N,h⟩:=list f z
  refine ⟨N,fun φ e=>?_⟩
  obtain ⟨A,k,g⟩:=h φ
  exact ⟨A,k,fun y b=>(g y (subset_closure b)).resolve_right (BoundaryAll.no_region e)⟩

end
end Three.BoundaryBound
