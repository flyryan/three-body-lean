import PhaseAltitudeDirection

/-! A short enough base leaves kinetic energy for an entire ellipse of velocities. -/
namespace Three.PhaseAltitude
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseMinimum PhaseOrbitBase
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}

theorem supply (h : ℝ) (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (d : Direction ℓ e) :
    ∃ P, Layout m t false ℓ e P ∧ toll m t false ℓ<capacity m t false h P := by
  let J:=toll m t false ℓ
  let N:=J+|h|+1
  have q : 0<N:=add_pos (add_pos_of_pos_of_nonneg (toll_pos m t false l)
    (abs_nonneg h)) zero_lt_one
  obtain ⟨P,k,f,g⟩:=layout m t l d (div_pos (core_pos m t) q)
  have v:=(bound w k.2.1 (base_valid k) (perp l k.2.2.1)).1
  rw [f,div_div_cancel₀ (core_pos m t).ne'] at v
  refine ⟨P,k,?_⟩
  rw [capacity,g,mul_one]
  change J<h+m.potential P
  change J+|h|+1<m.potential P at v
  linarith [neg_le_abs h]

theorem realize (h : ℝ) (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (d : Direction ℓ e) :
    ∃ P, ∃ F : ℝ→Triple, Function.Injective F ∧
      ∀ x, Realized m (SpinRates.states m h ℓ t false e) P (F x) := by
  obtain ⟨P,k,q⟩:=supply h l w d
  exact ⟨P,(many l w).mpr ⟨k,q⟩⟩

end
end Three.PhaseAltitude
