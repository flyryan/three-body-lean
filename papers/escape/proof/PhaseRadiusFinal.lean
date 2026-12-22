import PhaseRadiusEnergy

/-! No extra constant-length midpoint orbit above the relative equilibrium energy. -/
namespace Three.PhaseRadius
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread PhaseMinimum
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ}


lemma minimum {J T K : ℝ} (j : 0<J) (v : 0<R)
    (a : 2*K*R=T) (q : J=K*R^2) (u : h=K-T/R) : h=floorEnergy T J := by
  rw [floorEnergy,u]
  field_simp
  rw [←a,q]
  ring

theorem circle (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (c : m.CartesianMotion I p v) (i : s∈I)
    (d : (p s,v s)∈SpinRates.states m h ℓ t true e) (n : ¬Active t (p s,v s))
    (a : ∀ r∈I,RealPhase.dist (p r).pair t=R) : h=PhaseMinimum.threshold m t ℓ := by
  have z:=balance w d.1.1 n (acceleration c i a)
  apply minimum (toll_pos m t true l) (base_pos (Axial.base_ne d.1.1 t)) _
    (cost l w d n (radial c i a)) (total l w d n)
  rw [kinetic w n]
  linear_combination z/2

end
end Three.PhaseRadius
