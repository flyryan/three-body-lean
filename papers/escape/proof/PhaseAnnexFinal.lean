import PhaseAnnexJoin

/-! The least preserved polynomial set at the boundary has exactly two physical levels. -/
namespace Three.PhaseAnnex
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread PhaseRim
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ} {T : Set Snapshot}


def joined (m : Data) (t : Edge) (ℓ e : V ℝ) (h : ℝ) :=
  SpinRates.states m h ℓ t true e ∪ PhaseCompass.level m t ℓ (PhaseRim.energy m t ℓ h)

lemma contained (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t)) :
    joined m t ℓ e h ⊆ whole m ℓ t true := by
  rintro b (i|i)
  · exact PhaseWhole.subset l w i
  exact PhaseWhole.subset l w ((identify w e).mp i).1

theorem joined_polynomial (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (g : boundaryCase m t ℓ h) (a : Live m h ℓ t true e) :
    LineComplete.polynomial m (joined m t ℓ e h) := by
  have d:∀ r∈joined m t ℓ e h,m.Valid r:=fun _ f=>(contained l w f).1
  have o:PhaseRim.energy m t ℓ h≤0:=(costs l g).2.1.le.trans (costs l g).2.2.1.le
  apply (PhaseWhole.equations d).mpr
  intro r v x
  rcases either x with y|y
  · rcases (PhaseRim.zero_iff l w g a v).mp y with i|i
    · exact Or.inl i
    exact Or.inr (PhaseCompass.euler l w g i)
  exact Or.inr ((PhaseWhole.equations (m:=m) (S:=PhaseCompass.level m t ℓ (PhaseRim.energy m t ℓ h)) (fun _ b=>b.1.1)).mp (polynomial l w o) r v y)

theorem persists (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (h : ℝ) (e : V ℝ) :
    m.Persists (joined m t ℓ e h) :=
  join_preserved (PhaseRegion.stays l w _ _ _) (stays _ _ _ _)

theorem least (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (g : boundaryCase m t ℓ h) (a : LineComplete.polynomial m S)
    (u : m.Persists S) (v : ∀ r∈S,m.Valid r) (p : h∈seen m ℓ t true e S) :
    joined m t ℓ e h ⊆ S :=
  Set.union_subset (PhaseSample.fills l w a.sliced u p).2 (PhaseCompass.forced l w g a u v p)

end
end Three.PhaseAnnex
