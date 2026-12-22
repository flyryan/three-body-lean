import PhaseRealSufficient

/-! The unrestricted common real zero set of a changing rotating isosceles arc. -/
namespace Three.PhaseReal
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ}

theorem sector (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : Live m h ℓ t j e) :
    ordinaryZeros (SpinRates.states m h ℓ t j e) r ↔ PhaseLift.Test m h ℓ t j e r :=
  ⟨PhaseLift.necessary l w,sufficient l w a⟩

theorem ordinary (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (c : m.CartesianMotion I p v) (i : s∈I)
    (d : (p s,v s)∈SpinRates.states m h ℓ t j e) (n : Active t (p s,v s)) :
    ordinaryZeros (arc I p v) r ↔ PhaseLift.Test m h ℓ t j e r := by
  rw [←sector (r:=r) l w ⟨_,d,n⟩,ordinaryZeros,ordinaryZeros,
    (PhaseRegion.ordinary l w c i d n).2.1]

theorem signed (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (c : m.CartesianMotion I p v) (i : s∈I)
    (d : (p s,v s)∈SpinRates.states m h ℓ t j e) (n : Active t (p s,v s)) :
    ordinaryZeros (arc I p v) r ↔ Oriented m t j ℓ r ∧ ∃ A R, Lengths m h t j e r A R := by
  rw [ordinary l w c i d n,PhaseRoots.lifts l (by
    rintro rfl
    exact PhaseAltitude.direction d)]

end
end Three.PhaseReal
