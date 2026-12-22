import PhaseHalfOriented

/-! The real common zeros in the rotating-altitude case have every physical energy up to the source value. -/
namespace Three.PhaseHalf
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseRegion PhaseMinimum PhasePrice PhaseSpectrum 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {u v₀ J C D₀ : ℝ} {d δ K : ℝ}

theorem spectrum (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : Live m h ℓ t false e) :
    Energy m (SpinRates.states m h ℓ t false e) k ↔ k≤h := by
  refine ⟨PhaseSpectrum.upper l w a,fun z=>?_⟩
  rcases z.eq_or_lt with g|g
  · exact g.symm ▸ PhaseSpectrum.source a
  obtain ⟨r,y,i,f⟩:=same l w ((PhaseAltitude.live l w).mp a) g
  exact ⟨r,y.1.1,f,y.1.2.1⟩

theorem ordinary (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (c : m.CartesianMotion I p v) (i : s∈I)
    (d : (p s,v s)∈SpinRates.states m h ℓ t false e) :
    Energy m (arc I p v) k ↔ k≤h := by
  have n:=PhaseAltitude.active l w d
  exact (PhaseSpectrum.transfer l w c i d n).trans (spectrum l w ⟨_,d,n⟩)

end
end Three.PhaseHalf
