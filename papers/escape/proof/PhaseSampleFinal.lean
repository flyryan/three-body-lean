import PhaseSampleLevels

/-! Scattered changing levels suffice. A separating polynomial bounds their number. -/
namespace Three.PhaseSample
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ} {L : Finset ℝ} {F : CartesianRing}


theorem bound (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : LineComplete.sliced m S) (u : m.Persists S) (z : F∈cartEquations S)
    (d : F∉cartEquations (whole m ℓ t j)) (e : V ℝ) :
    ∃ L : Finset ℝ, (L:Set ℝ)=seen m ℓ t j e S ∧ L.card*2≤F.totalDegree := by
  have q : ∀ L : Finset ℝ, (L:Set ℝ) ⊆ seen m ℓ t j e S → L.card*2≤F.totalDegree :=
    fun L b=>le_of_not_gt fun n=>d (sample l w a u b z n)
  have t₀:(seen m ℓ t j e S).Finite:=by
    by_contra infinite
    obtain ⟨M,b,k⟩:=Set.Infinite.exists_subset_card_eq infinite (F.totalDegree+1)
    have := q M b
    omega
  exact ⟨t₀.toFinset,t₀.coe_toFinset,q _ t₀.coe_toFinset.subset⟩

theorem all_levels (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : LineComplete.sliced m S) (u : m.Persists S)
    (i : (seen m ℓ t j e S).Infinite) :
    cartEquations S ≤ cartEquations (whole m ℓ t j) := by
  intro F z
  obtain ⟨L,b,k⟩:=i.exists_subset_card_eq (F.totalDegree+1)
  exact sample l w a u b z (by omega)

theorem forces (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : LineComplete.polynomial m S) (u : m.Persists S)
    (v : ∀ r∈S,m.Valid r) (i : (seen m ℓ t j e S).Infinite) : whole m ℓ t j ⊆ S := by
  intro r b
  exact (equations v).mp a r b.1 fun _ f=>all_levels l w a.sliced u i f _ b

end
end Three.PhaseSample
