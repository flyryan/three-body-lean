import PhaseSampleTransfer

/-! In a preserved family, one changing seed fills its entire physical level. -/
namespace Three.PhaseSample
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ} {L : Finset ℝ} {F : CartesianRing}


def seen (m : Data) (ℓ : V ℝ) (t : Edge) (j : Bool) (e : V ℝ) (S : Set Snapshot) :=
  {h | ∃ r∈S, r∈SpinRates.states m h ℓ t j e ∧ Active t r}

theorem fills (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : LineComplete.sliced m S) (u : m.Persists S)
    (b : h∈seen m ℓ t j e S) : Live m h ℓ t j e ∧ SpinRates.states m h ℓ t j e ⊆ S := by
  obtain ⟨r,y,i,o⟩:=b
  refine ⟨⟨r,i,o⟩,?_⟩
  obtain ⟨I,p,v,c,z,x,d,_⟩:=(PhaseBarrier.launches l w).mpr (show
    (r.1,r.2)∈SpinRates.states m h ℓ t j e from i)
  have m0:(p 0,v 0)=r:=by rw [x,d]
  rw [←PhaseRegion.full l w i o,←m0]
  apply LineComplete.saturates a c z
  rintro _ ⟨k,b,rfl⟩
  exact u c z b (m0.symm ▸ y)

theorem sample (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : LineComplete.sliced m S) (u : m.Persists S)
    (b : (L:Set ℝ) ⊆ seen m ℓ t j e S) (z : F∈cartEquations S) (n : F.totalDegree<L.card*2) :
    F∈cartEquations (whole m ℓ t j) :=
  propagate l w (fun _ i=>(fills l w a u (b i)).1)
    (fun _ i _ k=>z _ ((fills l w a u (b i)).2 k)) n

end
end Three.PhaseSample
