import PhaseGlobalUnique

/-! All globally polynomial preserved families in either fixed spinning alignment, including reducible ones. -/
namespace Three.PhaseGlobal
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread PhaseRim PhaseList
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ} {T : Set Snapshot} {F : Set ℝ}


lemma proper (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (d : DataSet m t ℓ F T) (e : V ℝ) :
    pieces m t ℓ e F T ⊂ whole m ℓ t true := by
  refine ⟨pieces_valid l w d,?_⟩
  intro o
  obtain ⟨k,z⟩:=d.finite.bddAbove
  let h:=max k (PhaseMinimum.threshold m t ℓ)+1
  have p:k<h:=lt_add_of_le_of_pos (le_max_left _ _) one_pos
  have q:PhaseMinimum.threshold m t ℓ<h:=lt_add_of_le_of_pos (le_max_right _ _) one_pos
  obtain ⟨r,i,n⟩:=(PhaseOrbitBase.live (e:=e) l w).mpr q
  have u:h∈seen m ℓ t true e (pieces m t ℓ e F T):=⟨r,o (PhaseWhole.subset l w i),i,n⟩
  rw [seen_exact l w d e] at u
  exact p.not_ge (z u)

theorem classify (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (e : V ℝ) :
    S ⊆ whole m ℓ t true ∧ LineComplete.polynomial m S ∧ m.Persists S ↔
      S=whole m ℓ t true ∨ ∃ F T,canonical m t ℓ F T ∧ S=pieces m t ℓ e F T := by
  constructor
  · rintro ⟨v,a,u⟩
    by_cases o:S=whole m ℓ t true
    · exact .inl o
    exact .inr ⟨_,_,⟨extract l w v a u o e,fun _ p=>add_midpoint l w a.sliced u p⟩,
      recover l w v a.sliced u e⟩
  rintro (rfl|⟨F,T,d,rfl⟩)
  · exact ⟨Set.Subset.rfl,PhaseWhole.polynomial _ _ _ _,PhaseWhole.persists l w _⟩
  exact ⟨pieces_valid l w d.1,pieces_polynomial l w d.1 e,pieces_persist l w d.1 e⟩

theorem altitude (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t)) :
    S ⊆ whole m ℓ t false ∧ LineComplete.polynomial m S ∧ m.Persists S ↔
      S=whole m ℓ t false ∨ S=∅ := by
  constructor
  · rintro ⟨v,a,u⟩
    rcases S.eq_empty_or_nonempty with o|o
    · exact .inr o
    exact .inl (PhasePrime.minimal l w a u v o)
  rintro (rfl|rfl)
  · exact ⟨Set.Subset.rfl,PhaseWhole.polynomial _ _ _ _,PhaseWhole.persists l w _⟩
  refine ⟨Set.empty_subset _,⟨1,fun _=>1,?_⟩,fun _ _ _ _ _ _ _ _ i=>i.elim⟩
  intro r _
  simp

end
end Three.PhaseGlobal
