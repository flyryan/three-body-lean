import PhaseSealFinal

/-! One inclusion between changing levels implies equality of their Cartesian polynomial ideals. -/
namespace Three.PhaseCompare
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ}


lemma rigidity {P Q : Ideal CartesianRing} (f : P.IsPrime) (g : Q.IsPrime)
    (i : P.height=8) (u : Q.height=8) (h : P≤Q) : P=Q := by
  rcases h.eq_or_lt with r|r
  · exact r
  have p:=Ideal.height_add_one_le_of_lt_of_isPrime r
  rw [i,u] at p
  norm_num at p

theorem equal_ideals (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : Live m h ℓ t j e) (b : Live m k ℓ t j z)
    (u : cartEquations (SpinRates.states m h ℓ t j e) ≤
      cartEquations (SpinRates.states m k ℓ t j z)) :
    cartEquations (SpinRates.states m h ℓ t j e)=cartEquations (SpinRates.states m k ℓ t j z) := by
  obtain ⟨p,g,_⟩:=(geometry l w a).2.2.2
  obtain ⟨q,f,_⟩:=(geometry l w b).2.2.2
  exact rigidity p q g f u

end
end Three.PhaseCompare
