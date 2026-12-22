import PhaseFiniteFinal

/-! Any persistent extra branch must be the one circular midpoint family. -/
namespace Three.PhaseCoincide
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread PhaseMinimum
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ}


def surplus (m : Data) (t : Edge) (ℓ : V ℝ) (h : ℝ) :=
  PhaseMinimum.size m t ℓ * (h - PhaseMinimum.threshold m t ℓ) ∈ PhaseFinite.options m t

def exception (m : Data) (h : ℝ) (ℓ : V ℝ) (t : Edge) (j : Bool) (e : V ℝ) (r : Snapshot) :=
  j=true ∧ r∈SpinRates.states m (PhaseMinimum.threshold m t ℓ) ℓ t true e ∧ surplus m t ℓ h

set_option maxHeartbeats 750000 in
theorem necessary (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : Live m h ℓ t j e) (c : m.CartesianMotion I p v) (i : s∈I)
    (z : cartEquations (SpinRates.states m h ℓ t j e) ≤ cartEquations (arc I p v))
    (k : ℝ) (b : (p s,v s)∈SpinRates.states m k ℓ t j (Place.bearing t (p s).pair))
    (d : k≠h) : exception m h ℓ t j e (p s,v s) := by
  have n : ∀ x∈I,¬Active t (p x,v x):=by
    intro x u y
    have r:=(PhaseCompare.candidate l w a c u y).mp z
    exact d ((PhaseRegion.stays l w _ _ _ c i u b).1.2.1.symm.trans r.1.2.1)
  obtain rfl: j=true:=(PhaseRegion.inactive l w b (n s i)).1
  have b₀:=PhaseSpread.rebearing b e
  have f:=PhaseFinite.different (h:=h) l w c i d (e:=e) (by
    rintro _ ⟨x,u,rfl⟩
    exact ⟨PhaseRegion.stays l w _ _ _ c i u b₀,n x u,fun _ g=>z g _ (holds u)⟩)
  have y:=PhaseFinite.match_cost l w d b₀ (n s i) (fun _ g=>z g _ (holds i))
  subst k
  rw [((PhaseMinimum.critical l w).mp b₀).2.1] at y
  exact ⟨rfl,b₀,y⟩

end
end Three.PhaseCoincide
