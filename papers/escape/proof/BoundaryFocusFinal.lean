import BoundaryFocusFocus

/-! Eliminate the large scale from the selected polynomial. -/
namespace Three.BoundaryFocus
noncomputable section
open MvPolynomial Filter Topology Set SampleCritical SampleSwap SamplePoint BoundaryLift
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι]


theorem select [Nontrivial R] (f z : MvPolynomial ι R) :
    ∃ q : Polynomial (Polynomial R), q≠0 ∧
    ∀ (φ : R →+* ℝ) (y c : ℝ), y∈closure (values φ f z) →
      controls (values φ f z) y c → read (read φ c) y q=0 := by
  obtain ⟨d,hd,p,hp,j⟩:=choose_min f z
  obtain ⟨q,hq,a⟩:=large hp
  refine ⟨q,hq,?_⟩
  intro φ y c h g
  obtain ⟨u,k,_⟩:=approx h (c:=c) (lt_add_one ((y-c)^2))
  choose x e r b using fun L=>j φ c L ⟨u,k⟩
  have l : Tendsto (fun L=>eval₂Hom φ (x L) z) atTop (𝓝 y) :=
    focus hd h g (fun L=>⟨x L,e L,rfl⟩) b
  exact a (read φ c) l tendsto_id (Eventually.of_forall r)

end
end Three.BoundaryFocus
