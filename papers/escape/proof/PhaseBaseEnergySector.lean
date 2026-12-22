import PhaseWindowFinal

/-! A finite energy test for the entire changing family with rotating base. -/
namespace Three.PhaseBaseEnergy
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseRegion PhaseMinimum PhasePrice PhaseSpectrum PhaseWindow
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {u v₀ J C D₀ : ℝ} {d δ K : ℝ}

def Permitted (m : Data) (t : Edge) (ℓ : V ℝ) (h k : ℝ) :=
  k=h ∨ k<h ∧ PhaseWindow.Lower (core m t) (flank m t) (toll m t true ℓ) h ((h-k)/2)

theorem sector (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : Live m h ℓ t true e) :
    Energy m (SpinRates.states m h ℓ t true e) k ↔ Permitted m t ℓ h k := by
  have q:=(PhaseSpectrum.energy_iff l w a).mp (PhaseSpectrum.source a)
  exact (PhaseSpectrum.energy_iff l w a).trans
    (PhaseWindow.general (core_pos m t) (flank_pos m t) (toll_pos m t true l) q)

theorem ordinary (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (c : m.CartesianMotion I p v) (i : s∈I)
    (d : (p s,v s)∈SpinRates.states m h ℓ t true e) (n : Active t (p s,v s)) :
    Energy m (arc I p v) k ↔ Permitted m t ℓ h k :=
  (PhaseSpectrum.transfer l w c i d n).trans (sector l w ⟨_,d,n⟩)

end
end Three.PhaseBaseEnergy
