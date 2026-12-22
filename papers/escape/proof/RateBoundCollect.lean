import BoundaryBoundFinal

/-! Multiply the component bounds only after using centering. -/
namespace Three.RateBound
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial Set Filter Topology RateModel RateInput
variable {q v : Triple} {m : Data} {h : ℝ} {S : Set Snapshot} {ℓ : V ℝ}


lemma collect (N : Idx → ℕ) (q : Triple) (c : ∀ r∈S,m.Centered r.2)
    (h : ∀ i,∃ A : Finset ℝ,A.card≤N i ∧ readings S q i ⊆ (A : Set ℝ)) :
    ∃ U : Finset Triple,U.card≤∏ i,N i ∧ (U : Set Triple)=fibre S q := by
  classical
  choose A k v using h
  let U := (Fintype.piFinset A).image m.body
  refine ⟨U.filter (·∈fibre S q),?_,?_⟩
  · apply (Finset.card_filter_le _ _).trans
    apply Finset.card_image_le.trans
    rw [Fintype.card_piFinset]
    exact Finset.prod_le_prod (fun i _=>k i)
  ext y
  change y∈U.filter _ ↔ _
  rw [Finset.mem_filter]
  refine ⟨And.right,fun b=>⟨?_,b⟩⟩
  exact Finset.mem_image.mpr ⟨y.pair,Fintype.mem_piFinset.mpr
    (fun i=>v i ⟨y,b,rfl⟩),m.centered_body (c (q,y) b)⟩

end
end Three.RateBound
