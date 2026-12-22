import PhaseBearingUnit

/-! All live rotating branches with a given alignment have exactly the same position identities. -/
namespace Three.PhaseBearing
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseMinimum PhaseAltitude
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}

theorem positions (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : PhaseRegion.Live m h ℓ t j e) :
    PhaseSpace.Exact t j ℓ (SpinRates.states m h ℓ t j e) := by
  obtain ⟨n,u,_,p,d,g⟩:=PhaseRegion.geometry l w a
  exact PhaseSpace.complete (fun _ i=>i.1) p u n l
    (by unfold IsoStart.five; rw [d,g]; rfl) (fun _ i=>i.2.1.1)

theorem same {h' : ℝ} (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : PhaseRegion.Live m h ℓ t j e) (b : PhaseRegion.Live m h' ℓ t j z) :
    positionEquations (SpinRates.states m h ℓ t j e)=
      positionEquations (SpinRates.states m h' ℓ t j z) := by
  ext f
  exact ((positions l w a).1 f).trans ((positions l w b).1 f).symm

lemma forces {T : Set Snapshot} (a : m.algebraicOnEnergy h S) (s : ∀ r∈S,m.Valid r)
    (v : ∀ r∈T, m.Valid r ∧ m.energy r.1 r.2=h) (c : cartEquations S≤cartEquations T) :
    T⊆S := by
  obtain ⟨_,p,k⟩:=a
  intro r i
  exact (k r (v r i).1).mpr ⟨(v r i).2,fun j=>cart_iff.mp (c (show p j∈cartEquations S from
    cart_iff.mpr (fun b d=>((k b (s b d)).mp d).2 j))) r i⟩

end
end Three.PhaseBearing
