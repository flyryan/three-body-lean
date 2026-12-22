import PhaseCompareSeparate

/-! Two entire ordinary arcs, without assuming the competing alignment. -/
namespace Three.PhaseCompare
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ}


theorem candidate (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : Live m h ℓ t j e) (c : m.CartesianMotion I p v)
    (i : s∈I) (n : Active t (p s,v s)) :
    cartEquations (SpinRates.states m h ℓ t j e) ≤ cartEquations (arc I p v) ↔
      (p s,v s)∈SpinRates.states m h ℓ t j e := by
  constructor
  · intro x
    have y:=valid c _ (holds i)
    have g:ordinaryZeros (SpinRates.states m h ℓ t j e) (p s,v s):=
      fun _ f=>x f _ (holds i)
    have r:=PhasePrice.member l w y (PhaseLift.retains l w g) rfl
    rw [(PhaseRegion.ordinary l w c i r n).2.1] at x
    have k:=(levels l w a ⟨_,r,n⟩).mp x
    exact recover l w a y g k.1.symm
  intro d
  exact fun _ f _ b=>f _ ((PhaseRegion.ordinary l w c i d n).1 b)

theorem motion {I' : Set ℝ} {s' : ℝ} {p' v' : ℝ→Triple}
    (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (c : m.CartesianMotion I p v) (i : s∈I)
    (d : (p s,v s)∈SpinRates.states m h ℓ t j e) (n : Active t (p s,v s))
    (b : m.CartesianMotion I' p' v') (o : s'∈I') (g : Active t (p' s',v' s')) :
    cartEquations (arc I p v) ≤ cartEquations (arc I' p' v') ↔
      (p' s',v' s')∈SpinRates.states m h ℓ t j e := by
  rw [(PhaseRegion.ordinary l w c i d n).2.1]
  exact candidate l w ⟨_,d,n⟩ b o g

end
end Three.PhaseCompare
