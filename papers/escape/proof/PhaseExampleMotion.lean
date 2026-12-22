import PhaseExampleStart

/-! The rational release is on the required physical shell and leaves the midpoint. -/
namespace Three.PhaseExample
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseRegion PhaseMinimum PhasePrice PhaseSpectrum PhaseBaseEnergy
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {u v₀ J C D₀ : ℝ} {d δ K : ℝ}

lemma component :
    Axial.H .x points.pair=0 ∧ Axial.H .x rates.pair=(6:ℝ) • normal ∧
      normal ⋆₃ B .x points.pair=0 ∧ normal ⋆₃ B .x rates.pair=0 := by
  refine ⟨?_,?_,?_,?_⟩
  · funext i
    fin_cases i <;> norm_num [Axial.H,sides,points,Triple.pair,pack]
  · funext i
    fin_cases i <;> norm_num [Axial.H,sides,rates,normal,Triple.pair,pack]
  · norm_num [B,normal,dot3,sides,points,Triple.pair,pack]
  norm_num [B,normal,dot3,sides,rates,Triple.pair,pack]

lemma sector :
    (points,rates)∈SpinRates.states data (-2) normal .x true 0 := by
  obtain ⟨x,y,u,v⟩:=component
  refine ⟨⟨valid,?_,measured.2.2⟩,⟨⟨?_,u⟩,⟨?_,v⟩⟩,by simp⟩
  · change data.energy points rates= -2
    rw [Data.energy,measured.1,measured.2.1]
    norm_num
  · change Axial.H .x points.pair ×₃ normal=0
    rw [x,zero_cross]
  change Axial.H .x rates.pair ×₃ normal=0
  rw [y]
  funext i
  fin_cases i <;> norm_num [normal,cross]

lemma active : Active .x (points,rates) := by
  right
  change Axial.H .x rates.pair≠0
  rw [component.2.1]
  intro h
  have z:=congrFun h 2
  norm_num [normal] at z

end
end Three.PhaseExample
