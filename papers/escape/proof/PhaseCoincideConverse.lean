import PhaseCoincideNecessary

/-! The signed options at the circular radius are all attained. -/
namespace Three.PhaseCoincide
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread PhaseMinimum
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ}


theorem contact (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : Live m h ℓ t true e) (b : r∈SpinRates.states m k ℓ t true e)
    (n : ¬Active t r) (o : RealPhase.dist r.1.pair t*(h-k)∈PhaseFinite.options m t) :
    ordinaryZeros (SpinRates.states m h ℓ t true e) r := by
  apply (PhaseReal.sector l w a).mpr
  have y:=PhaseLift.physical l w b
  rw [←(PhasePotential.fixed_iff _ _).mpr (not_ne_iff.mp (not_or.mp n).1)] at y
  obtain ⟨p,_,f,g,_,v⟩:=y
  refine ⟨(PhaseWhole.subset l w b).2,?_⟩
  simp only [PhaseFinite.options,Set.mem_insert_iff,Set.mem_singleton_iff,PhasePotential.sum] at o
  field_simp at v
  rcases o with o|o|o
  · apply PhaseLift.Lengths.law_zero (u:= -RealPhase.dist r.1.pair t)
      (v:=RealPhase.dist r.1.pair t)
    exact ⟨neg_ne_zero.mpr p,p,by rw [f,neg_sq],g,by simp,by field_simp;linarith only [o,v]⟩
  · apply PhaseLift.Lengths.law_zero (u:=RealPhase.dist r.1.pair t)
      (v:= -RealPhase.dist r.1.pair t)
    exact ⟨p,neg_ne_zero.mpr p,f,by rw [g,neg_sq],by simp,by field_simp;linarith only [o,v]⟩
  · apply PhaseLift.Lengths.law_zero (u:= -RealPhase.dist r.1.pair t)
      (v:= -RealPhase.dist r.1.pair t)
    exact ⟨neg_ne_zero.mpr p,neg_ne_zero.mpr p,by rw [f,neg_sq],by rw [g,neg_sq],
      by simp,by field_simp;linarith only [o,v]⟩

theorem circle (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : Live m h ℓ t true e)
    (b : r∈SpinRates.states m (PhaseMinimum.threshold m t ℓ) ℓ t true e)
    (o : surplus m t ℓ h) :
    ordinaryZeros (SpinRates.states m h ℓ t true e) r := by
  apply contact l w a b (PhaseMinimum.euler l w b).1
  rwa [((PhaseMinimum.critical l w).mp b).2.1]

end
end Three.PhaseCoincide
