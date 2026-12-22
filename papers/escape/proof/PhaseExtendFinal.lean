import PhaseExtendCoordinates

/-! Transfer an arbitrary polynomial test to an endpoint even if the two velocity choices coincide there. -/
namespace Three.PhaseExtend
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ}

theorem endpoint (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (g : Segment m h t j ℓ f₁ f₂ f₃ f₄) (d : Basis j ℓ e X Y)
    (k : α^2=budget m h t j ℓ (f₁ 1) (f₂ 1) (f₃ 1) (f₄ 1)) :
    ordinaryZeros (SpinRates.states m h ℓ t j e)
      (PhaseResolve.start m t j ℓ X Y (f₁ 1) (f₂ 1) α (f₄ 1)) := by
  intro F a
  let z:=fun s a=>cartVars (PhaseResolve.start m t j ℓ X Y (f₁ s) (f₂ s) a (f₄ s))
  have i:=LinearAfter.test (z:=z) g.rule (coordinates g d) F
  apply i.transfer g.rule g.surplus _ k
  filter_upwards [g.positive] with s p
  intro v y
  exact a _ (PhaseLaunch.launch l w d p.1 p.2.1 p.2.2.1 p.2.2.2 y)

end
end Three.PhaseExtend
