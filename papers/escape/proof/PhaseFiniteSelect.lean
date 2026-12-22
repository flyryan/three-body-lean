import PhaseRadiusFinal

/-! One component of a finite cover contains the whole prime piece algebraically. -/
namespace Three.PhaseFinite
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread PhaseMinimum
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ}


lemma two {U W : Set Snapshot} (p : (cartEquations S).IsPrime) (f : S ⊆ U ∪ W) :
    cartEquations U ≤ cartEquations S ∨ cartEquations W ≤ cartEquations S := by
  by_contra! g
  obtain ⟨u,i,n⟩:=Set.not_subset.mp g.1
  obtain ⟨v,j,m⟩:=Set.not_subset.mp g.2
  apply p.mul_notMem n m
  intro r d
  rw [map_mul]
  exact (f d).elim (fun a=>mul_eq_zero.mpr (.inl (i r a)))
    (fun b=>mul_eq_zero.mpr (.inr (j r b)))

theorem choose {ι : Type} {A : Set ι} (u : A.Finite) (p : (cartEquations S).IsPrime)
    (T : ι → Set Snapshot) (g : ∀ r∈S,∃ i∈A,r∈T i) :
    ∃ i∈A,cartEquations (T i) ≤ cartEquations S := by
  classical
  by_contra! z
  let : Fintype A:=u.fintype
  have h : ∀ i:A,∃ f∈cartEquations (T i), f∉cartEquations S:=
    fun i=>Set.not_subset.mp (z i i.property)
  choose f a b using h
  have n (U : Finset A) : ∏ i∈U, f i∉cartEquations S:=by
    induction U using Finset.induction_on with
    | empty => rw [Finset.prod_empty];exact p.one_notMem
    | @insert i U ni ih => rw [Finset.prod_insert ni];exact p.mul_notMem (b i) ih
  apply n Finset.univ
  intro r i
  obtain ⟨j,v,c⟩:=g r i
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨j,v⟩ : A)) (a _ r c)

end
end Three.PhaseFinite
