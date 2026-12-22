import PhaseSpreadScale

/-! Lift a strict solution in reciprocal lengths to a changing state at the lower energy. -/
namespace Three.PhaseSpread
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ} {F : CartesianRing}


lemma rebearing (i : r∈SpinRates.states m h ℓ t true e) (z : V ℝ) :
    r∈SpinRates.states m h ℓ t true z := ⟨i.1,i.2.1,by simp⟩

theorem seed (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : LineComplete.polynomial m S) (u : m.Persists S) (v : ∀ r∈S,m.Valid r)
    (p : h∈seen m ℓ t true e S)
    (b : Leak (core m t) (flank m t) (toll m t true ℓ) h A R) :
    PhaseWindow.level (core m t) (flank m t) h A R∈seen m ℓ t true e S := by
  have f:PhasePrice.Pay true (core m t) (flank m t) (toll m t true ℓ) h A⁻¹ R⁻¹:=by
    rw [PhaseWindow.inverse,inv_inv,inv_inv];exact b.1
  obtain ⟨j,i⟩:=fills l w a.sliced u p
  obtain ⟨r,g,k,_,x⟩:=PhaseAttain.realize l w j f
  have d:PhasePrice.actual m t h A⁻¹ R⁻¹=PhaseWindow.level (core m t) (flank m t) h A R:=by
    change PhaseSpectrum.shift _ _ _ _ _=_
    rw [PhaseWindow.evaluate,inv_inv,inv_inv]
  rw [d] at g
  refine ⟨r,(equations v).mp a r g.1.1 (fun _ F=>k _ (fun _ e=>F _ (i e))),rebearing g e,x ?_⟩
  simpa only [PhasePrice.rho,ite_true,div_eq_mul_inv,inv_inv,inv_pow] using b.2.2

end
end Three.PhaseSpread
