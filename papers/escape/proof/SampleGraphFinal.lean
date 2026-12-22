import SampleGraphApproach

/-! Only the real feasibility and the common limit remain after algebraic encoding. -/
namespace Three.SampleGraph
noncomputable section
open MvPolynomial Filter Topology Set SampleSwap SampleLimit SampleTerm
variable {ι κ : Type} {P : Test ι} {f : Signal ι}


theorem late [Fintype ι] (b : SampleTerm.Rule P) (c : Term f) {Y : ℝ → ℝ}
    (h : ∀ᶠ s in atTop, converges P f s (Y s)) :
    ∃ q : Polynomial (Polynomial ℝ), q ≠ 0 ∧
      ∀ᶠ t in atTop, read (atClock t) (Y t) q = 0 := by
  obtain ⟨g,d,k⟩ := b
  obtain ⟨K,w,p,u,v,e,r⟩ := pair d c
  exact SampleLimit.late (p^2+u^2) v Y (h.mono fun _ l => transfer e r k l)

end
end Three.SampleGraph
