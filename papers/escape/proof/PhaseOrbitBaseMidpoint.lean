import PhaseOrbitBaseFamily

/-! Every admissible rotating-base midpoint has an Euler launch at precisely the prescribed energy. -/
namespace Three.PhaseOrbitBase
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseMinimum 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}


theorem radial (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (k : Layout m t true ℓ e P) (a : Axial.H t P.pair=0)
    (y : toll m t true ℓ≤capacity m t true h P) :
    ∃ U, Realized m (SpinRates.states m h ℓ t true e) P U ∧
      Axial.H t U.pair=0 ∧ LineLaunch.test m (P,U) := by
  have n:=PhaseBarrier.nonzero l y
  have u:=(fits n).mpr y
  let d:=radius t true P
  let A:=mu m t false*(d ⋆₃ d)
  have p:0<A:=square_pos _ _ _ n
  let b:=Real.sqrt (room m t true ℓ h P/A)
  have g : extra m t true ℓ d 0 b=room m t true ℓ h P := by
    change _*(0:ℝ)^2+A*b^2=_
    rw [zero_pow (by decide : 2≠0),mul_zero,zero_add,show b^2=room m t true ℓ h P/A from
      Real.sq_sqrt (div_nonneg u p.le),mul_div_cancel₀ _ p.ne']
  have i:=PhaseRates.launch l w k n g
  have v:=PhaseRates.along m t true ℓ d 0 b
  rw [zero_smul] at v
  exact ⟨_,(launches l w).mpr i,v,PhaseExclusion.midpoint i.1.1 w a v⟩

end
end Three.PhaseOrbitBase
