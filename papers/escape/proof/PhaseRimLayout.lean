import PhaseRimPrice

/-! A tangent placement at the extra energy has just one admissible velocity. -/
namespace Three.PhaseRim
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread PhaseMinimum
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ} {d J : ℝ}


def tangent (m : Data) (t : Edge) (ℓ e : V ℝ) (r : Snapshot) :=
  Layout m t true ℓ e r.1 ∧ RealPhase.dist r.1.pair t=separation m t ℓ ∧
  Axial.H t r.1.pair=0 ∧ r.2=rate m t true ℓ (B t r.1.pair) 0 0

lemma tight (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (g : boundaryCase m t ℓ h)
    (k : Layout m t true ℓ e P) (a : RealPhase.dist P.pair t=separation m t ℓ)
    (o : Axial.H t P.pair=0) :
    toll m t true ℓ=capacity m t true (energy m t ℓ h) P := by
  have f:=(PhasePotential.maximum w k.2.1 (base_valid k) (perp l k.2.2.1)).mpr o
  rw [capacity_base,f,a]
  exact (costs l g).2.2.2.1.symm

theorem at_energy (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (g : boundaryCase m t ℓ h) (i : tangent m t ℓ e r) :
    r∈SpinRates.states m (energy m t ℓ h) ℓ t true e :=
  (PhaseBarrier.boundary (U:=r.2) l w i.1 (tight l w g i.1 i.2.1 i.2.2.1)).mpr i.2.2.2

lemma middle (i : tangent m t ℓ e r) : ¬Active t r ∧ B t r.1.pair ⋆₃ B t r.2.pair=0 := by
  have y:=PhaseRates.along m t true ℓ (B t r.1.pair) 0 0
  have f:=PhaseRates.around m t true ℓ (B t r.1.pair) 0 0
  rw [zero_smul,←i.2.2.2] at y
  rw [zero_smul,zero_add,←i.2.2.2] at f
  change B t r.2.pair=_ at f
  rw [f]
  exact ⟨not_or.mpr ⟨not_not.mpr i.2.2.1,not_not.mpr y⟩,SpinRates.perpendicular _ _⟩

theorem contributes (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (g : boundaryCase m t ℓ h) (a : Live m h ℓ t true e) (i : tangent m t ℓ e r) :
    ordinaryZeros (SpinRates.states m h ℓ t true e) r := by
  apply PhaseCoincide.contact l w a (at_energy l w g i) (middle i).1
  rw [i.2.1,(costs l g).2.2.2.2]
  exact Set.mem_insert _ _

end
end Three.PhaseRim
