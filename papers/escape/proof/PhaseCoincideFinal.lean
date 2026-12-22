import PhaseCoincideConverse

/-! A single snapshot decides whether every equation holds throughout a competing motion. -/
namespace Three.PhaseCoincide
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread PhaseMinimum
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ}


set_option maxHeartbeats 700000 in
theorem candidate (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : Live m h ℓ t j e) (c : m.CartesianMotion I p v) (i : s∈I) :
    cartEquations (SpinRates.states m h ℓ t j e) ≤ cartEquations (arc I p v) ↔
      (p s,v s)∈SpinRates.states m h ℓ t j e ∨ exception m h ℓ t j e (p s,v s) := by
  constructor
  · intro z
    have y:=valid c _ (holds i)
    have g:ordinaryZeros (SpinRates.states m h ℓ t j e) (p s,v s):=
      fun _ f=>z f _ (holds i)
    by_cases d : m.energy (p s) (v s)=h
    · exact Or.inl (PhaseCompare.recover l w a y g d)
    have b:=PhasePrice.member l w y (PhaseLift.retains l w g) rfl
    exact Or.inr (necessary l w a c i z (m.energy (p s) (v s)) b d)
  rintro (b|⟨rfl,b,f⟩)
  · rintro _ g _ ⟨x,u,rfl⟩
    exact g (p x,v x) (PhaseRegion.stays l w h j e c i u b)
  rintro _ g _ ⟨x,u,rfl⟩
  have y:=PhaseRegion.stays l w (PhaseMinimum.threshold m t ℓ) true e c i u b
  exact circle (r:=(p x,v x)) l w a y f _ g

theorem motion {I' : Set ℝ} {s' : ℝ} {p' v' : ℝ→Triple}
    (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (c : m.CartesianMotion I p v) (i : s∈I)
    (d : (p s,v s)∈SpinRates.states m h ℓ t j e) (n : Active t (p s,v s))
    (b : m.CartesianMotion I' p' v') (o : s'∈I') :
    cartEquations (arc I p v) ≤ cartEquations (arc I' p' v') ↔
      (p' s',v' s')∈SpinRates.states m h ℓ t j e ∨
        exception m h ℓ t j e (p' s',v' s') := by
  rw [(PhaseRegion.ordinary l w c i d n).2.1]
  exact candidate l w ⟨_,d,n⟩ b o

end
end Three.PhaseCoincide
