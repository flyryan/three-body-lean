import FreeImpulseBracket

/-! The closed geometric derivative is exactly the reading of the physical first variation. -/
namespace Three.FreeImpulse
noncomputable section
open RealPhase PathForce TailKernel TailChart LaunchChart MassForm FreeTangent ImpulseBridge Filter Topology
variable {m : Data} {σ s t : ℝ} {p z : State} {w : Point} {q v : V ℝ} {e : Edge}


variable {sh : Fin 12 → ℝ}

theorem readout (g : Eligible m p) (sh : Fin 12 → ℝ) (z : State) :
    fderiv ℝ (row m sh) p z = fun i => omega m (column m (sh i) p) z := by
  have d : HasFDerivAt (row m sh) (fderiv ℝ (row m sh) p) (p+(0:ℝ) • z) := by
    simpa using (g.diff sh).hasFDerivAt
  have a := d.comp_hasDerivAt (f:=fun t : ℝ => p+t • z) 0 (travel p z)
  funext i
  exact (hasDerivAt_pi.mp a i).unique (row_rate g (sh i) z)

theorem injective (g : Eligible m p) (d : Function.Injective sh) :
    Function.Injective (fun x : ImpulseGeometry.Input => fun i =>
      omega m (column m (sh i) p) (ImpulseGeometry.slice p.2 x)) := by
  intro a b h
  apply g.rank d
  dsimp only
  rw [readout g,readout g]
  exact h

end
end Three.FreeImpulse
