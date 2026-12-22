import PhaseExclusionFinal

/-! A single changing seed determines the entire aligned family at its energy and spin. -/
namespace Three.PhaseRegion
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {e : V ℝ}


def Active (t : Edge) (r : Snapshot) :=
  Axial.H t r.1.pair≠0 ∨ Axial.H t r.2.pair≠0

theorem full (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : r∈SpinRates.states m h ℓ t j e) (n : Active t r) :
    hull m r=SpinRates.states m h ℓ t j e := by
  have v:=(PhaseExclusion.criterion a.1 l w a.2.1).mpr n
  have d:=PhaseSector.index a.1 l w (PhaseExclusion.fixed l a.2.1)
  rw [PhaseSector.identified a.1.1 v,PhaseSector.family,d,a.1.2.1,a.1.2.2]
  cases j
  · rw [a.2.2 rfl]
  ext b
  simp [SpinRates.states]

end
end Three.PhaseRegion
