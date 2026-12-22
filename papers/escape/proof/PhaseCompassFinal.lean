import PhaseCompassCover

/-! Every preserved polynomial set containing the boundary level contains an entire second Euler level. -/
namespace Three.PhaseCompass
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread PhaseRim ApsisEnergy
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ} {d J : ℝ}


theorem includes_hull (a : LineComplete.sliced m S) (u : m.Persists S)
    (v : m.Valid r) (i : r∈S) : hull m r ⊆ S := by
  obtain ⟨I,p,w,j,x,y,c⟩:=m.local_existence (show m.Valid (r.1,r.2) from v)
  have z:(p 0,w 0)=r:=Prod.ext x y
  rw [←z]
  have h:(p 0,w 0)∈S:=by rwa [z]
  apply LineComplete.saturates a c j
  rintro _ ⟨b,d,rfl⟩
  exact u c j d h

theorem forced (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (g : boundaryCase m t ℓ h) (a : LineComplete.polynomial m S)
    (u : m.Persists S) (v : ∀ r∈S,m.Valid r) (p : h∈seen m ℓ t true e S) :
    level m t ℓ (PhaseRim.energy m t ℓ h) ⊆ S := by
  obtain ⟨o,d⟩:=PhaseSample.fills l w a.sliced u p
  intro b y
  obtain ⟨r,i,f⟩:=hit l w g e y
  have z:=(at_energy l w g i).1.1
  have x:ordinaryZeros S r:=fun _ b=>contributes l w g o i _ (fun _ h=>b _ (d h))
  exact includes_hull a.sliced u z ((PhaseWhole.equations v).mp a r z x) f

end
end Three.PhaseCompass
