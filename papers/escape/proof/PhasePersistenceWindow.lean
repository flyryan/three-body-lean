import PhaseCoincideFinal

/-! Circular matches at a different energy always require an open interval of other signed matches. -/
namespace Three.PhasePersistence
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread PhaseMinimum PhaseCoincide
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ} {d J : ℝ}


lemma growth (a : 0<c) (b : 0<d) (i : 0<J)
    (g : PhaseMinimum.optimal (c+d) J*(h-floorEnergy (c+d) J)∈({2*c,2*d,2*(c+d)} : Set ℝ)) :
    openSign c d J h := by
  have p:0<c+d:=add_pos a b
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at g
  rcases le_or_gt d c with s|s
  · left
    have r : 2*d≤PhaseMinimum.optimal (c+d) J*(h-floorEnergy (c+d) J):=by
      rcases g with g|g|g <;> rw [g] <;> linarith
    unfold PhaseMinimum.optimal floorEnergy at *
    field_simp at r ⊢
    nlinarith only [r,sq_pos_of_pos b,mul_pos a b]
  right
  refine ⟨s,?_⟩
  have r : 2*c≤PhaseMinimum.optimal (c+d) J*(h-floorEnergy (c+d) J):=by
    rcases g with g|g|g <;> rw [g] <;> linarith
  unfold PhaseMinimum.optimal floorEnergy at *
  field_simp at r ⊢
  nlinarith only [r,sq_pos_of_pos a]

theorem open_match (l : ℓ≠0) (g : surplus m t ℓ h) :
    openSign (core m t) (flank m t) (toll m t true ℓ) h :=
  growth (core_pos _ _) (flank_pos _ _) (toll_pos _ _ _ l) g

theorem regular (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : Live m h ℓ t true e) (b : m.CartesianMotion I p v) (i : s∈I)
    (g : ¬openSign (core m t) (flank m t) (toll m t true ℓ) h) :
    cartEquations (SpinRates.states m h ℓ t true e) ≤ cartEquations (arc I p v) ↔
      (p s,v s)∈SpinRates.states m h ℓ t true e := by
  rw [PhaseCoincide.candidate l w a b i]
  exact or_iff_left (fun y=>g (open_match l y.2.2))

end
end Three.PhasePersistence
