import PhaseListData

/-! Every admissible assembly is polynomial among all valid points and preserved. -/
namespace Three.PhaseList
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread PhaseRim
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ} {T : Set Snapshot} {F : Set ℝ}


lemma accepts (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (d : DataSet m t ℓ F T) (u : h∈F) (b : m.Valid r)
    (o : ordinaryZeros (SpinRates.states m h ℓ t true e) r) :
    r∈pieces m t ℓ e F T := by
  rcases (d.ranges h u).2 with a|a
  · exact Or.inr ⟨h,u,PhaseSeal.actual l w a b o⟩
  have y:Live m h ℓ t true e:=(PhaseOrbitBase.live l w).mpr (d.ranges h u).1
  rcases (PhaseRim.zero_iff l w a y b).mp o with g|g
  · exact Or.inr ⟨h,u,g⟩
  exact Or.inl (d.boundary h u a (PhaseCompass.euler l w a g))

theorem pieces_polynomial (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (d : DataSet m t ℓ F T) (e : V ℝ) : LineComplete.polynomial m (pieces m t ℓ e F T) := by
  have v:∀ r∈pieces m t ℓ e F T,m.Valid r:=fun _ i=>(pieces_valid l w d i).1
  apply (PhaseWhole.equations v).mpr
  intro r b x
  rcases component (W:=fun h=>SpinRates.states m h ℓ t true e) (T:=T) d.finite x with p|⟨h,u,p⟩
  · have a:∀ r∈T,m.Valid r:=fun _ i=>(d.aligned i).1
    exact Or.inl ((PhaseWhole.equations a).mp d.polynomial r b p)
  exact accepts l w d u b p

theorem assemble (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (d : DataSet m t ℓ F T) (e : V ℝ) :
    let S:=pieces m t ℓ e F T
    S⊆whole m ℓ t true ∧ LineComplete.polynomial m S ∧ m.Persists S ∧
      seen m ℓ t true e S=F :=
  ⟨pieces_valid l w d,pieces_polynomial l w d e,pieces_persist l w d e,seen_exact l w d e⟩

end
end Three.PhaseList
