import PhaseAltitudeSupply

/-! At any energy both axial orientations occur. An ordinary member never reaches a lineup. -/
namespace Three.PhaseAltitude
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseMinimum PhaseOrbitBase
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}

theorem triangle (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (i : r∈SpinRates.states m h ℓ t false e) : area r≠0 := by
  intro z
  have d:=(positions (P:=r.1) l w).mp ⟨r.2,i⟩
  have n:=(Umbilic.pos (base_valid d.1)).ne'
  obtain ⟨c,b⟩:=Symmetry.Gram.Coordinates.proportional (Axial.aligned z t) n
  have a:=perp l d.1.2.2.1
  rw [b,dot_mul] at a
  apply PhaseBarrier.nonzero l d.2
  change Axial.H t r.1.pair=0
  rw [b,(mul_eq_zero.mp a).resolve_right n,zero_smul]

theorem live (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t)) :
    PhaseRegion.Live m h ℓ t false e ↔ Direction ℓ e := by
  constructor
  · rintro ⟨r,i,_⟩
    exact direction i
  intro d
  obtain ⟨P,f,_,g⟩:=realize h l w d
  have i:=(launches l w).mp (g 0)
  exact ⟨_,i,active l w i⟩

theorem nonempty (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t)) :
    (SpinRates.states m h ℓ t false e).Nonempty ↔ Direction ℓ e := by
  refine ⟨fun ⟨_,i⟩=>direction i,fun d=>?_⟩
  obtain ⟨r,i,_⟩:=(live (h:=h) l w).mpr d
  exact ⟨r,i⟩

end
end Three.PhaseAltitude
