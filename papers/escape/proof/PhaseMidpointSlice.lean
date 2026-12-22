import PhaseAnnexFinal

/-! The pure midpoint portion is cut out by polynomial equations and is preserved separately. -/
namespace Three.PhaseMidpoint
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseAnchor PhaseLink Filter Topology PhaseRegion PhaseWhole PhaseSample PhaseCut PhaseWindow PhaseSpread PhaseRim
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ} {f₁ f₂ f₃ f₄ W : ℝ→ℝ} {T : Set Snapshot}


def portion (t : Edge) (S : Set Snapshot) := S ∩ PhaseSelect.midpoint t

lemma polynomial (a : LineComplete.polynomial m S) (v : ∀ r∈S, m.Valid r) (t : Edge) :
    LineComplete.polynomial m (portion t S) := by
  have q:∀ r∈portion t S,m.Valid r:=fun _ i=>v _ i.1
  apply (PhaseWhole.equations q).mpr
  intro r y z
  exact ⟨(PhaseWhole.equations v).mp a r y fun _ f=>z _ (fun _ i=>f _ i.1),
    PhaseSelect.inactive_zero fun _ f=>z _ (fun _ i=>f _ i.2)⟩

theorem euler (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (y : r∈whole m ℓ t true) (n : ¬Active t r) :
    r∈PhaseCompass.level m t ℓ (m.energy r.1 r.2) :=
  (PhaseAnnex.identify w _).mpr ⟨PhasePrice.member l w y.1 y.2 rfl,n⟩

lemma stays (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (u : m.Persists S) (v : S ⊆ whole m ℓ t true) : m.Persists (portion t S) := by
  intro I p z c s x i o d
  exact ⟨u c i o d.1,PhaseAnnex.inactive (PhaseAnnex.stays _ _ _ _ c i o
    (euler l w (v d.1) d.2))⟩

end
end Three.PhaseMidpoint
