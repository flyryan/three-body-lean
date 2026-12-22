import PhaseSpreadSeed

/-! A changing state above the threshold forces both orientations and every energy. -/
namespace Three.PhaseSpread
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ} {F : CartesianRing}


theorem rotating (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : LineComplete.polynomial m S) (u : m.Persists S) (v : ∀ r∈S,m.Valid r)
    (p : h∈seen m ℓ t true e S)
    (o : openSign (core m t) (flank m t) (toll m t true ℓ) h) :
    whole m ℓ t true ⊆ S := by
  obtain ⟨x,y,b⟩:=PhaseCut.leak (core_pos m t) (flank_pos m t) (toll_pos m t true l) o
  have d:=fills l w a.sliced u (seed l w a u v p b)
  refine entire l w d.1 ?_ v a
  unfold PhaseBand.Band
  filter_upwards [band b] with k i
  obtain ⟨A,R,r,z⟩:=i
  rw [←z]
  exact (fills l w a.sliced u (seed l w a u v p r)).2

theorem ordinary (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (c : m.CartesianMotion I p v) (i : s∈I)
    (d : (p s,v s)∈SpinRates.states m h ℓ t true e) (n : Active t (p s,v s))
    (o : openSign (core m t) (flank m t) (toll m t true ℓ) h)
    (a : LineComplete.polynomial m S) (u : m.Persists S) (q : ∀ r∈S,m.Valid r) :
    arc I p v ⊆ S ↔ whole m ℓ t true ⊆ S := by
  constructor
  · intro b
    exact rotating l w a u q ⟨_,b (holds i),d,n⟩ o
  intro b
  exact ((PhaseRegion.ordinary l w c i d n).1.trans (PhaseWhole.subset l w)).trans b

end
end Three.PhaseSpread
