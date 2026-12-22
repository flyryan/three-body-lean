import PhaseBandEnergy

/-! A band of energies frees the axial rate at every real endpoint. -/
namespace Three.PhaseBand
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ}


theorem endpoint (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (g : Segment m h t j ℓ f₁ f₂ f₃ f₄) (d : Basis j ℓ e X Y)
    (u : Band m h ℓ t j e S) (α : ℝ) :
    ordinaryZeros S (PhaseResolve.start m t j ℓ X Y (f₁ 1) (f₂ 1) α (f₄ 1)) := by
  obtain ⟨a,k,pa,ha,tk,b⟩:=vary l g α
  have spread:∀ᶠ s in 𝓝 (0:ℝ),SpinRates.states m (k s) ℓ t j e ⊆ S:=tk.eventually u
  intro F pF
  let z:=fun s a=>cartVars (PhaseResolve.start m t j ℓ X Y (f₁ s) (f₂ s) a (f₄ s))
  have i:=LinearAfter.test (z:=z) pa.sq (PhaseExtend.coordinates g d) F
  have f:=compose i pa
  rw [←ha]
  apply f.vanish
  filter_upwards [g.positive,spread] with s p hS
  exact pF _ (hS (PhaseLaunch.launch l w d p.1 p.2.1 p.2.2.1 p.2.2.2 (b s)))

end
end Three.PhaseBand
